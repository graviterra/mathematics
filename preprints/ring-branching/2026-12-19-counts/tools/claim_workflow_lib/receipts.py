"""Fail-closed receipt reconciliation, freshness and scoped review reporting."""
from __future__ import annotations

from pathlib import Path
import re
from typing import Any

from evidence_cas import regular_bytes
from .common import WorkflowError, digest, read_json, relative, sha, verify_pins, hash_transaction
from .recipes import expected_commands, expected_command_timeouts, writer_source, emitted_checker_source
from .artifacts import validate_manifest, setup_from_manifest, validate_imports
from .lean_text import has_kernel_assertion
from .model import find_stage

RECEIPT_SCHEMA = "tetrastereo.claim-receipt.v1"
MEMORY_CAP = 8 * 1024**3


def valid_memory(value: dict[str, Any]) -> bool:
    return (isinstance(value, dict)
            and all(type(value.get(key)) is int and 0 < value[key] <= MEMORY_CAP
                    for key in ("memory_max_bytes", "own_memory_max_bytes"))
            and value.get("memory_swap_max_bytes") == 0
            and isinstance(value.get("cgroup"), str) and value["cgroup"].startswith("0::/"))


def receipt_paths(directory: Path) -> list[Path]:
    if not directory.exists():
        return []
    if directory.is_symlink():
        raise WorkflowError("Receipt directory must not be a symlink")
    result = []
    for child in sorted(directory.iterdir()):
        if child.is_symlink():
            raise WorkflowError("Symlink in receipt directory")
        if child.is_dir() and (child / "RECEIPT.json").exists():
            result.append(child / "RECEIPT.json")
    return result


@hash_transaction
def validate_receipt(path: Path, plan: dict[str, Any], root: Path,
                     visiting: frozenset[str] = frozenset()) -> dict[str, Any]:
    key = str(path)
    if key in visiting:
        raise WorkflowError("Cyclic receipt prerequisites")
    row = read_json(path)
    if not isinstance(row, dict):
        raise WorkflowError("Receipt must be an object")
    claim, stage = find_stage(plan, row.get("claim"), row.get("role"))
    expected_timeouts = expected_command_timeouts(stage)
    recorded_timeouts = row.get("command_timeouts_seconds")
    if (row.get("schema") != RECEIPT_SCHEMA or row.get("status") != "PASSED"
            or row.get("implementation_id") != stage["implementation_id"]
            or row.get("scientific_id") != claim["scientific_id"]
            or row.get("project_root") != str(root)
            or row.get("exit_code") != 0 or row.get("timed_out") is not False
            or row.get("source_stable") is not True
            or row.get("memory_stable") is not True
            or type(row.get("timeout_seconds")) is not int
            or row.get("timeout_seconds") != max(expected_timeouts)
            or not isinstance(recorded_timeouts, list)
            or any(type(value) is not int for value in recorded_timeouts)
            or recorded_timeouts != expected_timeouts
            or not valid_memory(row.get("memory_before"))
            or not valid_memory(row.get("memory_after"))
            or row.get("memory_before") != row.get("memory_after")):
        raise WorkflowError("Receipt is unsuccessful, stale or lacks enforced controls")
    for name, expected in (("source_pins", stage["source_pins"]), ("control_pins", stage["control_pins"]),
                           ("science_pins", claim["science_pins"])):
        if row.get(name) != expected:
            raise WorkflowError("Receipt pins differ: " + name)
        verify_pins(root, expected)
    files = row.get("files")
    if not isinstance(files, dict) or not files or not {"COMMANDS.json", "PLAN.json", "CHECK.log", "EXECUTION.log"}.issubset(files):
        raise WorkflowError("Receipt is missing execution evidence")
    for file, expected in {**stage["source_pins"], **stage["control_pins"], **claim["science_pins"]}.items():
        if files.get("inputs/" + file) != expected:
            raise WorkflowError("Receipt lacks the exact source/control snapshot")
    verify_pins(path.parent, files)
    commands = read_json(path.parent / "COMMANDS.json")
    if commands != expected_commands(stage, path.parent, row.get("emission"), root):
        raise WorkflowError("Receipt did not execute the registered fixed recipe")
    check_log = regular_bytes(path.parent / "CHECK.log").decode()
    selected = [line.strip() for line in check_log.splitlines() if line.startswith("  TetraStereo.")]
    if selected != stage["modules"]:
        raise WorkflowError("Receipt helper check did not inspect the exact source closure")
    execution_log = regular_bytes(path.parent / "EXECUTION.log").decode(errors="replace")
    if re.search(r"\b(?:warning|error):", execution_log):
        raise WorkflowError("Execution log contains a warning or error")
    if stage["endpoint"]["recipe"] == "module":
        match = re.search(r"^bounded Lean build: completed \[(\d+)/(\d+)\] modules$", execution_log, re.MULTILINE)
        if not match or int(match[1]) != len(stage["modules"]) or int(match[2]) < int(match[1]):
            raise WorkflowError("Module receipt lacks bounded-helper completion")
    frozen = read_json(path.parent / "PLAN.json")
    if frozen != stage:
        raise WorkflowError("Receipt does not preserve exact stage plan")
    artifacts = row.get("artifacts")
    if not isinstance(artifacts, dict) or not artifacts:
        raise WorkflowError("Receipt lacks compiled artifact bindings")
    required = {".lake/build/lib/lean/" + module.replace(".", "/") + suffix
                for module in stage["modules"] for suffix in (".olean", ".ilean")}
    for module in stage["modules"]:
        for suffix in (".olean.server", ".olean.private", ".ir"):
            relative_path = ".lake/build/lib/lean/" + module.replace(".", "/") + suffix
            if (root / relative_path).exists():
                required.add(relative_path)
    if not required.issubset(artifacts):
        raise WorkflowError("Receipt lacks exact artifact closure")
    verify_pins(root, artifacts)
    manifest = validate_manifest(root, row.get("artifact_verification", {}), stage["modules"])
    prerequisites = row.get("prerequisites", {})
    expected_keys = set(stage["prerequisites"]) | {"claim:" + name for name in stage["claim_prerequisites"]}
    if not isinstance(prerequisites, dict) or set(prerequisites) != expected_keys:
        raise WorkflowError("Missing required prerequisite receipt")
    predecessors = {}
    for previous, binding in prerequisites.items():
        if not isinstance(binding, dict) or set(binding) != {"path", "sha256"}:
            raise WorkflowError("Malformed prerequisite binding")
        previous_path = Path(binding["path"])
        if not previous_path.is_absolute() or sha(previous_path) != binding["sha256"]:
            raise WorkflowError("Changed prerequisite receipt")
        prior = validate_receipt(previous_path, plan, root, visiting | {key})
        if previous.startswith("claim:"):
            if prior["claim"] != previous[6:] or prior["role"] != stage.get("claim_prerequisite_roles", {}).get(previous[6:], "emitted-file"):
                raise WorkflowError("Wrong claim prerequisite")
        elif prior["claim"] != row["claim"] or prior["role"] != previous:
            raise WorkflowError("Wrong role prerequisite")
        predecessors[previous] = prior
    if row["role"] in {"writer", "emitted-file"}:
        if row["artifact_verification"] != predecessors["compiler"]["artifact_verification"]:
            raise WorkflowError("Driver did not use the authenticated compiler artifacts")
        expected_setup = setup_from_manifest(root, manifest, "ClaimWorkflowDriver" if row["role"] == "writer" else "ClaimWorkflowEmitted")
        if "SETUP.json" not in files or read_json(path.parent / "SETUP.json") != expected_setup:
            raise WorkflowError("Driver setup differs from authenticated inputs")
        emission = row.get("emission")
        if not isinstance(emission, dict) or set(emission) != {"path", "sha256", "bytes"}:
            raise WorkflowError("Missing genuine emission binding")
        emitted = Path(emission["path"])
        if not emitted.is_absolute() or sha(emitted) != emission["sha256"] or emitted.stat().st_size != emission["bytes"]:
            raise WorkflowError("Emitted bytes changed")
        if row["role"] == "writer":
            wanted = path.parent / "emitted" / claim["stages"]["writer"]["endpoint"]["file_name"]
            if emitted != wanted or row.get("fresh_output") is not True:
                raise WorkflowError("Writer must bind its newly created output")
            if "DRIVER.lean" not in files or regular_bytes(path.parent / "DRIVER.lean").decode() != writer_source(stage, path.parent):
                raise WorkflowError("Writer lacks its exact generated driver")
            if execution_log.splitlines().count("CLAIM_WORKFLOW_REAL_WRITER_COMPLETED") != 1:
                raise WorkflowError("Writer lacks real-production completion")
        elif emission != predecessors["writer"].get("emission"):
            raise WorkflowError("Verifier checked different bytes than the production writer")
        if row["role"] == "emitted-file":
            validate_imports(root, regular_bytes(emitted).decode(), expected_setup, manifest)
            required_files = {"ASSERTION.lean", "ASSERTION_SETUP.json", "ASSERTION.log", "ClaimWorkflowEmitted.olean"}
            if not required_files.issubset(files):
                raise WorkflowError("Missing independent emitted theorem assertion")
            if regular_bytes(path.parent / "ASSERTION.lean").decode() != emitted_checker_source(stage):
                raise WorkflowError("Changed emitted theorem assertion driver")
            assertion_setup = {**expected_setup, "name": "ClaimWorkflowAssertion", "importArts": {
                **expected_setup["importArts"], "ClaimWorkflowEmitted": [str(path.parent / "ClaimWorkflowEmitted.olean")]}}
            if read_json(path.parent / "ASSERTION_SETUP.json") != assertion_setup:
                raise WorkflowError("Emitted assertion did not import the exact fresh artifact")
            assertion_log = regular_bytes(path.parent / "ASSERTION.log").decode(errors="replace")
            if (assertion_log.splitlines().count("CLAIM_WORKFLOW_EMITTED_ASSERTION_COMPLETED") != 1
                    or re.search(r"\b(?:warning|error):", assertion_log)):
                raise WorkflowError("Emitted kernel-only assertion did not complete")
            theorem = stage["endpoint"]["theorem"]
            if not has_kernel_assertion(regular_bytes(emitted).decode(), theorem):
                raise WorkflowError("Exact emitted file lacks the registered kernel-only assertion")
    return row


@hash_transaction
def reconcile(plan: dict[str, Any], root: Path, directory: Path) -> dict[str, Any]:
    accepted: dict[tuple[str, str], tuple[Path, dict[str, Any]]] = {}
    rejected = []
    for path in receipt_paths(directory):
        try:
            row = validate_receipt(path, plan, root)
            accepted[(row["claim"], row["role"])] = (path, row)
        except (OSError, ValueError, KeyError, TypeError) as error:
            rejected.append({"path": str(path), "reason": str(error)})
    from .review import review_tasks
    claims = []
    for claim in plan["claims"]:
        roles = {}
        for role in claim["stages"]:
            item = accepted.get((claim["id"], role))
            roles[role] = ({"status": "CURRENT", "receipt": str(item[0]), "sha256": sha(item[0])}
                           if item else {"status": "MISSING_OR_STALE"})
        technical = all(value["status"] == "CURRENT" for value in roles.values())
        review = claim["review"]["effective_status"]
        claims.append({"id": claim["id"], "scientific_id": claim["scientific_id"], "roles": roles,
                       "technical_status": "ACCEPTED" if technical else "INCOMPLETE",
                       "scientific_review": review, "review_scope": claim["review"]["scope"],
                       "human_status": claim["review"].get("human_status"),
                       "source_status": claim["review"].get("source_status"),
                       "adoption_status": claim["review"].get("adoption_status"),
                       "scientific_adoption_created": False,
                       "review_tasks": review_tasks(plan, {claim["id"]})})
    return {"schema": "tetrastereo.claim-status.v1", "plan_id": plan["plan_id"], "claims": claims,
            "rejected_receipts": rejected, "source_approval_created": False, "release_certification_created": False}
