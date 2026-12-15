"""Three fixed guarded recipes: module build, real writer, exact emitted-file check."""
from __future__ import annotations

from contextlib import contextmanager, nullcontext
from datetime import datetime, timezone
import fcntl
import stat
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
from typing import Any

from evidence_cas import absolute_path, regular_bytes, secure_open
from .common import WorkflowError, fresh_directory, read_json, sha, verify_pins, write_json, write_new
from .model import find_stage
from .receipts import MEMORY_CAP, RECEIPT_SCHEMA, reconcile, valid_memory, validate_receipt
from .recipes import COMMAND_TIMEOUT, expected_command_timeouts, lean_string, writer_source, expected_commands, emitted_checker_source
from .artifacts import validate_manifest, setup_from_manifest, validate_imports, artifact_lock
from .lean_text import has_kernel_assertion
from .processes import execute

TIMEOUT = COMMAND_TIMEOUT


def memory_scope(cgroot: Path = Path("/sys/fs/cgroup"), membership_path: Path = Path("/proc/self/cgroup")) -> dict[str, Any]:
    membership = membership_path.read_text()
    entries = [line[3:] for line in membership.splitlines() if line.startswith("0::")]
    if len(entries) != 1 or not entries[0].startswith("/") or ".." in Path(entries[0]).parts:
        raise WorkflowError("Unified cgroup required")
    group = cgroot / entries[0].lstrip("/")
    if group.resolve() != group or not group.is_relative_to(cgroot):
        raise WorkflowError("Unsafe cgroup membership")
    current = group
    limits = []
    while True:
        path = current / "memory.max"
        if not path.exists():
            if current == cgroot:
                break
            raise WorkflowError("Aggregate memory controller missing")
        value = path.read_text().strip()
        if value != "max":
            limits.append(int(value))
        if current == cgroot:
            break
        current = current.parent
    own = (group / "memory.max").read_text().strip()
    swap = (group / "memory.swap.max").read_text().strip()
    if own == "max" or not limits or swap != "0":
        raise WorkflowError("Direct/effective <=8 GiB and zero swap are required")
    result = {"memory_max_bytes": min(limits), "own_memory_max_bytes": int(own),
              "memory_swap_max_bytes": int(swap), "cgroup": "0::" + entries[0], "group": str(group)}
    if not valid_memory(result):
        raise WorkflowError("Direct/effective positive <=8 GiB and zero swap are required")
    return result



def environment() -> dict[str, str]:
    result = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS", "LAKE_ENV", "ELAN_TOOLCHAIN"):
        result.pop(key, None)
    result["LEAN_NUM_THREADS"] = "1"
    return result


def run_command(argv: list[str], root: Path, log: Path, timeout: int = TIMEOUT) -> tuple[int, bool]:
    return execute(argv, root, log, environment(), timeout)


def artifact_pins(root: Path, modules: list[str]) -> dict[str, str]:
    result = {}
    for module in modules:
        stem = root / ".lake/build/lib/lean" / module.replace(".", "/")
        for suffix in (".olean", ".ilean", ".olean.server", ".olean.private", ".ir"):
            path = stem.with_name(stem.name + suffix)
            if suffix in (".olean", ".ilean") or path.exists():
                result[str(path.relative_to(root))] = sha(path)
    return result


def _run_stage_locked(plan: dict[str, Any], root: Path, name: str, role: str,
              receipt_root: Path, attempt: Path) -> dict[str, Any]:
    assert_loaded_controls(root)
    if not __debug__ or sys.flags.optimize:
        raise WorkflowError("Optimized Python is forbidden")
    claim, stage = find_stage(plan, name, role)
    planned_timeouts = expected_command_timeouts(stage)
    if str(root) != plan["project_root"] or Path.cwd().resolve() != root:
        raise WorkflowError("Run from the exact planned project root")
    absolute_path(attempt)
    if attempt.parent != receipt_root:
        raise WorkflowError("Attempt must be one fresh direct child of the receipt directory")
    for pins in (stage["source_pins"], stage["control_pins"], claim["science_pins"]):
        verify_pins(root, pins)
    status = reconcile(plan, root, receipt_root)
    statuses = {item["id"]: item for item in status["claims"]}
    predecessors = {}
    previous_rows = {}
    requested = [(previous, name, previous) for previous in stage["prerequisites"]]
    requested += [("claim:" + dependency, dependency, stage.get("claim_prerequisite_roles", {}).get(dependency, "emitted-file")) for dependency in stage["claim_prerequisites"]]
    for key, dependency, prior_role in requested:
        previous = statuses[dependency]["roles"][prior_role]
        if previous["status"] != "CURRENT":
            raise WorkflowError("Missing current prerequisite: " + key)
        path = Path(previous["receipt"])
        predecessors[key] = {"path": str(path), "sha256": sha(path)}
        previous_rows[key] = validate_receipt(path, plan, root)
    memory_before = memory_scope()
    fresh_directory(attempt)
    write_json(attempt / "PLAN.json", stage)
    commands: list[list[str]] = []
    command_timeouts: list[int] = []
    files = {"PLAN.json": sha(attempt / "PLAN.json")}
    row: dict[str, Any] = {
        "schema": RECEIPT_SCHEMA, "claim": name, "role": role, "status": "FAILED",
        "project_root": str(root), "implementation_id": stage["implementation_id"],
        "scientific_id": claim["scientific_id"], "source_pins": stage["source_pins"],
        "control_pins": stage["control_pins"], "science_pins": claim["science_pins"],
        "prerequisites": predecessors, "memory_before": memory_before, "memory_after": None,
        "memory_stable": False, "source_stable": False, "timeout_seconds": max(planned_timeouts),
        "command_timeouts_seconds": command_timeouts,
        "exit_code": None, "timed_out": False, "artifacts": {}, "files": files,
        "started_at": datetime.now(timezone.utc).isoformat(),
    }
    try:
        # Preserve the exact inputs as well as their current-location hashes.
        for path, expected in {**stage["source_pins"], **stage["control_pins"], **claim["science_pins"]}.items():
            destination = attempt / "inputs" / path
            destination.parent.mkdir(parents=True, exist_ok=True)
            write_new(destination, regular_bytes(root / path))
            if sha(destination) != expected:
                raise WorkflowError("Input changed during snapshot: " + path)
            files["inputs/" + path] = expected
        # The check recipe never invokes Lean. Its exact selected list is compared with the plan.
        check = [sys.executable, "tools/build_lean_project_bounded.py", "--check", "--module", stage["module"]]
        commands.append(check)
        command_timeouts.append(planned_timeouts[0])
        code, timed_out = run_command(check, root, attempt / "CHECK.log", timeout=planned_timeouts[0])
        row["exit_code"], row["timed_out"] = code, timed_out
        files["CHECK.log"] = sha(attempt / "CHECK.log")
        inspected = [line.strip() for line in regular_bytes(attempt / "CHECK.log").decode().splitlines()
                     if line.startswith("  TetraStereo.")]
        if code or timed_out or inspected != stage["modules"]:
            raise WorkflowError("Bounded helper --check does not match the frozen plan")
        prior_artifacts = None
        recipe = stage["endpoint"]["recipe"]
        if recipe != "module":
            prior = previous_rows["compiler"]
            prior_artifacts = prior["artifacts"]
            verify_pins(root, prior_artifacts)
            row["artifact_verification"] = prior["artifact_verification"]
            manifest = validate_manifest(root, row["artifact_verification"], stage["modules"])
            setup = setup_from_manifest(root, manifest, "ClaimWorkflowDriver" if role == "writer" else "ClaimWorkflowEmitted")
            write_json(attempt / "SETUP.json", setup)
            files["SETUP.json"] = sha(attempt / "SETUP.json")
        if role == "writer":
            write_new(attempt / "DRIVER.lean", writer_source(stage, attempt).encode())
            files["DRIVER.lean"] = sha(attempt / "DRIVER.lean")
            validate_imports(root, writer_source(stage, attempt), setup, manifest)
            row["fresh_output"] = not (attempt / "emitted").exists()
        elif role == "emitted-file":
            row["emission"] = previous_rows["writer"]["emission"]
            emitted = Path(row["emission"]["path"])
            validate_imports(root, regular_bytes(emitted).decode(), setup, manifest)
            if not has_kernel_assertion(regular_bytes(emitted).decode(), stage["endpoint"]["theorem"]):
                raise WorkflowError("Emitted file lacks its registered kernel-only assertion")
            write_new(attempt / "ASSERTION.lean", emitted_checker_source(stage).encode())
            files["ASSERTION.lean"] = sha(attempt / "ASSERTION.lean")
        planned_commands = expected_commands(stage, attempt, row.get("emission"), root)
        for index, command in enumerate(planned_commands[1:]):
            if memory_scope() != memory_before:
                raise WorkflowError("Memory scope changed before execution")
            if role == "emitted-file" and index == 1:
                fresh_artifact = attempt / "ClaimWorkflowEmitted.olean"
                files[fresh_artifact.name] = sha(fresh_artifact)
                assertion_setup = {**setup, "name": "ClaimWorkflowAssertion",
                                   "importArts": {**setup["importArts"], "ClaimWorkflowEmitted": [str(fresh_artifact)]}}
                write_json(attempt / "ASSERTION_SETUP.json", assertion_setup)
                files["ASSERTION_SETUP.json"] = sha(attempt / "ASSERTION_SETUP.json")
            commands.append(command)
            command_timeouts.append(planned_timeouts[index + 1])
            log_name = "EXECUTION.log" if index == 0 else "ASSERTION.log"
            code, timed_out = run_command(command, root, attempt / log_name,
                                          timeout=planned_timeouts[index + 1])
            row["exit_code"], row["timed_out"] = code, timed_out
            files[log_name] = sha(attempt / log_name)
            log = regular_bytes(attempt / log_name).decode(errors="replace")
            if code or timed_out or re.search(r"\b(?:warning|error):", log):
                raise WorkflowError("Execution failed, timed out or emitted diagnostics")
        if recipe == "module":
            proof = attempt / "artifact-proof/VERIFIED_ARTIFACTS.json"
            row["artifact_verification"] = {"path": str(proof), "sha256": sha(proof)}
            validate_manifest(root, row["artifact_verification"], stage["modules"])
        if role == "emitted-file" and log.splitlines().count("CLAIM_WORKFLOW_EMITTED_ASSERTION_COMPLETED") != 1:
            raise WorkflowError("Exact emitted theorem assertion did not execute")
        if role == "writer":
            if log.splitlines().count("CLAIM_WORKFLOW_REAL_WRITER_COMPLETED") != 1:
                raise WorkflowError("Missing genuine production-writer completion")
            emitted = attempt / "emitted" / stage["endpoint"]["file_name"]
            data = regular_bytes(emitted)
            row["emission"] = {"path": str(emitted), "sha256": sha(emitted), "bytes": len(data)}
            files[str(emitted.relative_to(attempt))] = sha(emitted)
        if prior_artifacts is not None:
            verify_pins(root, prior_artifacts)
        row["artifacts"] = artifact_pins(root, stage["modules"])
        for pins in (stage["source_pins"], stage["control_pins"], claim["science_pins"]):
            verify_pins(root, pins)
        for binding in predecessors.values():
            if sha(Path(binding["path"])) != binding["sha256"]:
                raise WorkflowError("Prerequisite receipt changed during execution")
            validate_receipt(Path(binding["path"]), plan, root)
        if role == "emitted-file" and sha(Path(row["emission"]["path"])) != row["emission"]["sha256"]:
            raise WorkflowError("Emitted bytes changed during verification")
        row["source_stable"] = True
        row["memory_after"] = memory_scope()
        row["memory_stable"] = row["memory_after"] == memory_before
        if not row["memory_stable"]:
            raise WorkflowError("Aggregate memory protection changed")
        row["status"] = "PASSED"
    except (OSError, ValueError, KeyError, TypeError) as error:
        row["failure"] = str(error)
    finally:
        write_json(attempt / "COMMANDS.json", commands)
        files["COMMANDS.json"] = sha(attempt / "COMMANDS.json")
        row["finished_at"] = datetime.now(timezone.utc).isoformat()
        write_json(attempt / "RECEIPT.json", row)
    return row


@contextmanager
def project_lock(root: Path):
    """One runner per project cache; never wait behind another large process tree."""
    cache = root / ".cache"
    cache.mkdir(exist_ok=True)
    with secure_open(cache, directory=True) as parent:
        fd = os.open("claim-workflow.lock", os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600, dir_fd=parent)
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise WorkflowError("Project lock is not a regular file")
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise WorkflowError("Another claim workflow is using this project cache") from error
        yield
    finally:
        os.close(fd)


def run_stage(plan: dict[str, Any], root: Path, name: str, role: str,
              receipt_root: Path, attempt: Path) -> dict[str, Any]:
    # Module builds acquire this lock in the child helper. Writers and emitted-file
    # checks read the same cache directly and must exclude direct helper mutations.
    with project_lock(root), (artifact_lock(root) if role in {"writer", "emitted-file"} else nullcontext()):
        return _run_stage_locked(plan, root, name, role, receipt_root, attempt)


def assert_loaded_controls(root: Path) -> None:
    """Read-only cross-root planning is allowed; executing other loaded controls is not."""
    from . import LOADED_SOURCE_HASHES
    for path, expected in LOADED_SOURCE_HASHES.items():
        if not Path(path).is_relative_to(root / "tools") or sha(Path(path)) != expected:
            raise WorkflowError("Loaded workflow source bytes differ from the planned controls")
    for name, module in list(sys.modules.items()):
        if name.startswith("claim_workflow_lib.") or name in {"claim_workflow", "evidence_cas", "build_lean_project_bounded"}:
            location = getattr(module, "__file__", None)
            if location is not None:
                actual = Path(location).absolute()
                if not actual.is_relative_to(root / "tools"):
                    raise WorkflowError("Loaded workflow controls belong to a different project root")
                if str(actual) not in LOADED_SOURCE_HASHES:
                    raise WorkflowError("Loaded workflow control has no source-execution binding")
