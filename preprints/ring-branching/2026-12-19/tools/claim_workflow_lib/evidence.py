"""Fresh CAS packages binding technical acceptance to retained exact execution evidence.

Verification checks archived bytes and revalidates current local receipts; it does not replay
Lean and does not turn storage integrity into scientific approval. Original receipts and the
current project checkout remain required for the current-acceptance check.
"""
from __future__ import annotations

from pathlib import Path
from typing import Any

import evidence_cas as cas
from .common import WorkflowError, digest, fields, fresh_directory, read_json, sha, validate_hash, write_json, hash_transaction
from .model import load_catalog, make_plan, verify_plan_identity
from .artifacts import artifact_provenance_inputs
from .receipts import reconcile, validate_receipt
from .review import acceptance

SCHEMA = "tetrastereo.claim-evidence-package.v1"


def _required_claims(plan: dict[str, Any], selected: set[str]) -> set[str]:
    claims = {claim["id"]: claim for claim in plan["claims"]}
    if not selected or selected - claims.keys():
        raise WorkflowError("Known nonempty package claim selection required")
    result = set(selected)
    pending = list(selected)
    while pending:
        for dependency in claims[pending.pop()]["depends_on"]:
            if dependency not in result:
                result.add(dependency)
                pending.append(dependency)
    return result


@hash_transaction
def _collect_inputs(plan: dict[str, Any], root: Path, status: dict[str, Any], required: set[str]) -> dict[str, str]:
    """Bind originals and every receipt member, including exact source and artifact snapshots."""
    files: dict[str, str] = {}

    def add(path: Path, expected: str | None = None) -> None:
        path = cas.absolute_path(path)
        actual = sha(path)
        if expected is not None and actual != validate_hash(expected):
            raise WorkflowError("Input changed before packaging: " + str(path))
        key = str(path)
        if key in files and files[key] != actual:
            raise WorkflowError("Conflicting package input")
        files[key] = actual

    add(root / plan["catalog_path"])
    if digest(read_json(root / plan["catalog_path"])) != plan["catalog_sha256"]:
        raise WorkflowError("Catalog changed before packaging")
    claims = {claim["id"]: claim for claim in plan["claims"]}
    for claim in plan["claims"]:
        for relative, pin in {**claim["science_pins"], **claim["review"]["evidence_pins"]}.items():
            add(root / relative, pin)
    seen = set()

    def receipt(path: Path) -> None:
        if str(path) in seen:
            return
        seen.add(str(path))
        row = validate_receipt(path, plan, root)
        add(path)
        for relative, pin in row["files"].items():
            add(path.parent / relative, pin)
        for relative, pin in {**row["source_pins"], **row["control_pins"], **row["science_pins"], **row["artifacts"]}.items():
            add(root / relative, pin)
        for artifact_path, pin in artifact_provenance_inputs(row["artifact_verification"]).items():
            add(Path(artifact_path), pin)
        if row.get("emission"):
            add(Path(row["emission"]["path"]), row["emission"]["sha256"])
        for predecessor in row["prerequisites"].values():
            previous = Path(predecessor["path"])
            add(previous, predecessor["sha256"])
            receipt(previous)

    by_id = {claim["id"]: claim for claim in status["claims"]}
    for name in sorted(required):
        for role in claims[name]["stages"]:
            state = by_id[name]["roles"][role]
            if state["status"] != "CURRENT":
                raise WorkflowError("Required dependency evidence is missing: " + name + "/" + role)
            receipt(Path(state["receipt"]))
    return dict(sorted(files.items()))


def create_package(plan: dict[str, Any], root: Path, receipt_root: Path,
                   destination: Path, selected: set[str] | None = None) -> dict[str, Any]:
    verify_plan_identity(plan)
    root, receipt_root, destination = (cas.absolute_path(path) for path in (root, receipt_root, destination))
    if plan["project_root"] != str(root):
        raise WorkflowError("Package root differs from prepared plan")
    requested = {claim["id"] for claim in plan["claims"]} if selected is None else selected
    required = _required_claims(plan, requested)
    status = reconcile(plan, root, receipt_root)
    accepted = acceptance(plan, status, requested)
    input_files = _collect_inputs(plan, root, status, required)
    for path in map(Path, input_files):
        if destination == path or destination in path.parents or path in destination.parents:
            raise WorkflowError("Fresh package destination overlaps an input")
    fresh_directory(destination)
    # Failed preparations remain as incomplete new attempts; no existing artifact is modified.
    write_json(destination / "PLAN.json", plan)
    write_json(destination / "ACCEPTANCE.json", accepted)
    inputs = [{"label": "input-" + str(index).zfill(6), "path": path, "kind": "file"}
              for index, path in enumerate(input_files)]
    bindings = {row["path"]: {"logical": row["label"], "sha256": input_files[row["path"]]} for row in inputs}
    selection = {"schema": "tetrastereo.claim-package-selection.v1", "selected_claims": sorted(requested),
                 "required_claims": sorted(required), "receipt_root": str(receipt_root), "input_bindings": bindings}
    write_json(destination / "SELECTION.json", selection)
    for file in ("PLAN.json", "ACCEPTANCE.json", "SELECTION.json"):
        inputs.append({"label": file, "path": str(destination / file), "kind": "file"})
    write_json(destination / "CAPTURE_INPUTS.json", {"inputs": inputs})
    captured = cas.capture(destination / "CAPTURE_INPUTS.json", destination / "cas")
    current = acceptance(plan, reconcile(plan, root, receipt_root), requested)
    if current != accepted:
        raise WorkflowError("Acceptance changed during capture")
    if _collect_inputs(plan, root, status, required) != input_files:
        raise WorkflowError("Package inputs changed during capture")
    bound_names = ("PLAN.json", "ACCEPTANCE.json", "SELECTION.json", "CAPTURE_INPUTS.json",
                   "cas/MANIFEST.json", "cas/INPUTS.json", "cas/STATUS.json", "cas/objects.tar.gz")
    package = {"schema": SCHEMA, "status": "TECHNICAL_ACCEPTANCE_CAPTURED",
               "plan_id": plan["plan_id"], "acceptance_id": accepted["acceptance_id"],
               "verification_mode": "PRESERVED_WORKSPACE_WITH_OPTIONAL_SOURCE_EQUIVALENCE",
               "files": {file: sha(destination / file) for file in bound_names},
               "capture": captured, "new_human_judgment_created": False, "new_adoption_created": False}
    package["package_id"] = digest(package)
    write_json(destination / "PACKAGE.json", package)
    return verify_claim_package(destination, root, plan)


@hash_transaction
def verify_claim_package(destination: Path, root: Path, plan: dict[str, Any], *, mode: str = "current") -> dict[str, Any]:
    """Validate retained original evidence; optionally prove exact target source equivalence.

    Source-equivalent evidence still requires the original checkout/receipts/artifacts. It
    never rewrites absolute receipt paths or certifies execution in the target checkout.
    """
    if mode not in {"current", "source-equivalent"}:
        raise WorkflowError("Unknown package verification mode")
    destination, root = cas.absolute_path(destination), cas.absolute_path(root)
    package = read_json(destination / "PACKAGE.json")
    fields(package, {"schema", "status", "plan_id", "acceptance_id", "verification_mode", "files", "capture",
                     "new_human_judgment_created", "new_adoption_created", "package_id"}, "claim package")
    if (package["schema"] != SCHEMA or package["status"] != "TECHNICAL_ACCEPTANCE_CAPTURED"
            or package["package_id"] != digest({key: value for key, value in package.items() if key != "package_id"})
            or package["new_human_judgment_created"] is not False or package["new_adoption_created"] is not False
            or package["verification_mode"] != "PRESERVED_WORKSPACE_WITH_OPTIONAL_SOURCE_EQUIVALENCE"):
        raise WorkflowError("Invalid typed package identity")
    expected_names = {"PLAN.json", "ACCEPTANCE.json", "SELECTION.json", "CAPTURE_INPUTS.json",
                      "cas/MANIFEST.json", "cas/INPUTS.json", "cas/STATUS.json", "cas/objects.tar.gz"}
    if not isinstance(package["files"], dict) or set(package["files"]) != expected_names:
        raise WorkflowError("Package metadata members differ")
    for name, pin in package["files"].items():
        if sha(destination / name) != validate_hash(pin):
            raise WorkflowError("Changed package member: " + name)
    captured = cas.verify_package(destination / "cas")
    if captured != package["capture"]:
        raise WorkflowError("Archive verification differs from package receipt")
    frozen = read_json(destination / "PLAN.json")
    verify_plan_identity(frozen)
    verify_plan_identity(plan)
    if plan["project_root"] != str(root) or package["plan_id"] != frozen["plan_id"]:
        raise WorkflowError("Package/current plan root or identity differs")
    original_root = cas.absolute_path(frozen["project_root"])
    original_catalog = load_catalog(original_root / frozen["catalog_path"], original_root)
    original_plan = make_plan(original_root, original_catalog, frozen["catalog_path"])
    if original_plan != frozen:
        raise WorkflowError("Preserved original workspace changed since acceptance")
    if mode == "current" and (original_root != root or frozen != plan):
        raise WorkflowError("Current verification requires the original workspace; select source-equivalent explicitly")
    def comparable(candidate: dict[str, Any]) -> dict[str, Any]:
        return {key: value for key, value in candidate.items() if key not in {"project_root", "plan_id"}}
    if comparable(plan) != comparable(frozen):
        raise WorkflowError("Target source/control/science/catalog is not exactly equivalent to accepted evidence")
    selection = read_json(destination / "SELECTION.json")
    fields(selection, {"schema", "selected_claims", "required_claims", "receipt_root", "input_bindings"}, "package selection")
    if selection["schema"] != "tetrastereo.claim-package-selection.v1":
        raise WorkflowError("Unknown package selection")
    selected = set(selection["selected_claims"])
    if selection["selected_claims"] != sorted(selected) or selection["required_claims"] != sorted(_required_claims(frozen, selected)):
        raise WorkflowError("Package selection or dependency closure differs")
    receipt_root = cas.absolute_path(selection["receipt_root"])
    status = reconcile(frozen, original_root, receipt_root)
    expected = acceptance(frozen, status, selected)
    recorded = read_json(destination / "ACCEPTANCE.json")
    if recorded != expected or recorded["acceptance_id"] != package["acceptance_id"]:
        raise WorkflowError("Current acceptance does not match package")
    current_inputs = _collect_inputs(frozen, original_root, status, set(selection["required_claims"]))
    bindings = selection["input_bindings"]
    if not isinstance(bindings, dict) or set(bindings) != set(current_inputs):
        raise WorkflowError("Package did not capture exactly the required inputs")
    manifest = read_json(destination / "cas/MANIFEST.json")
    inventory = manifest["inventory"]["files"]
    logical = set()
    for path, binding in bindings.items():
        fields(binding, {"logical", "sha256"}, "package input binding")
        label = cas.logical_path(binding["logical"])
        if label in logical or binding["sha256"] != current_inputs[path] or inventory.get(label, {}).get("sha256") != current_inputs[path]:
            raise WorkflowError("Missing, duplicate or changed captured input binding")
        logical.add(label)
    for file in ("PLAN.json", "ACCEPTANCE.json", "SELECTION.json"):
        if inventory.get(file, {}).get("sha256") != package["files"][file]:
            raise WorkflowError("Archive metadata differs from typed package")
        logical.add(file)
    if set(inventory) != logical:
        raise WorkflowError("Unexpected or missing archived input")
    return {"schema": "tetrastereo.claim-package-verification.v1", "package_id": package["package_id"],
            "acceptance_id": package["acceptance_id"],
            "status": "VERIFIED_CURRENT_TECHNICAL_ACCEPTANCE" if mode == "current" else "VERIFIED_SOURCE_EQUIVALENT_EVIDENCE",
            "original_workspace": str(original_root), "target_workspace": str(root),
            "original_technical_acceptance": "CURRENT", "target_source_equivalence": "EXACT",
            "current_workspace_execution_ready": "VERIFIED" if mode == "current" else "NOT_ESTABLISHED",
            "original_workspace_required": True, "standalone_archive_technical_verification": False,
            "selected_claims": sorted(selected), "captured": captured,
            "lean_replayed": False, "new_human_judgment_created": False, "new_adoption_created": False}
