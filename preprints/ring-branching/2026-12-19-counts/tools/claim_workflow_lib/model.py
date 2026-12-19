"""One canonical claim graph; no subprocess or scientific-approval side effects."""
from __future__ import annotations

from pathlib import Path
from typing import Any

import build_lean_project_bounded as bounded
from .lean_text import imports as lean_imports
from .common import WorkflowError, digest, fields, identifier, read_json, relative, sha, validate_hash, verify_pins

SCHEMA = "tetrastereo.claim-catalog.v1"
PLAN_SCHEMA = "tetrastereo.claim-plan.v1"
ROLES = ("source-model", "runtime", "compiler", "writer", "emitted-file")
PROFILES = {"family-v1": ROLES, "proof-v1": ("proof",), "figure-transcription-v1": ("transcription",)}
ALL_ROLES = tuple(dict.fromkeys(role for roles in PROFILES.values() for role in roles))
PREREQUISITES = {
    "source-model": [], "runtime": [], "compiler": ["source-model", "runtime"],
    "writer": ["compiler"], "emitted-file": ["compiler", "writer"], "proof": [], "transcription": [],
}
CONTEXT = ("lean-toolchain", "lakefile.lean", "lake-manifest.json")


def roles_for_claim(claim: dict[str, Any]) -> tuple[str, ...]:
    profile = claim.get("profile", "family-v1")
    if profile not in PROFILES:
        raise WorkflowError("Unknown claim profile: " + str(profile))
    return PROFILES[profile]


def terminal_role(claim: dict[str, Any]) -> str:
    return roles_for_claim(claim)[-1]


def load_catalog(path: Path, root: Path) -> dict[str, Any]:
    document = read_json(path)
    fields(document, {"schema", "claims"}, "catalog")
    if document["schema"] != SCHEMA or not isinstance(document["claims"], list) or not document["claims"]:
        raise WorkflowError("Unknown/empty claim catalog")
    ids = set()
    for claim in document["claims"]:
        required = {"id", "title", "science", "scientific_dependencies", "depends_on", "roles", "review"}
        optional = {"profile", "science_depends_on", "figure"}
        if not isinstance(claim, dict) or not required.issubset(claim) or set(claim) - required - optional:
            raise WorkflowError("Unexpected fields in claim")
        roles = roles_for_claim(claim)
        profile = claim.get("profile", "family-v1")
        name = identifier(claim["id"])
        if name in ids:
            raise WorkflowError("Duplicate claim: " + name)
        ids.add(name)
        if not isinstance(claim["title"], str) or not claim["title"]:
            raise WorkflowError("Claim title required")
        relative(claim["science"])
        science = read_json(root / claim["science"])
        fields(science, {"schema", "claim", "domain", "judgment", "limits"}, "scientific identity")
        if science["schema"] != "tetrastereo.scientific-identity.v1" or science["claim"] != name:
            raise WorkflowError("Scientific identity does not name its claim")
        for key in ("domain", "judgment", "limits"):
            if not isinstance(science[key], str) or not science[key].strip():
                raise WorkflowError("Nonempty scientific scope required")
        pins = claim["scientific_dependencies"]
        if not isinstance(pins, dict) or (not pins and profile != "proof-v1"):
            raise WorkflowError("Scientific dependencies required")
        for file, pin in pins.items():
            relative(file)
            validate_hash(pin)
        verify_pins(root, pins)
        if (not isinstance(claim["depends_on"], list) or any(not isinstance(item, str) for item in claim["depends_on"])
                or len(set(claim["depends_on"])) != len(claim["depends_on"])):
            raise WorkflowError("Unique claim dependencies required")
        for dependency in claim["depends_on"]:
            identifier(dependency)
        scientific = claim.get("science_depends_on", claim["depends_on"])
        if not isinstance(scientific, list) or any(not isinstance(item, str) for item in scientific):
            raise WorkflowError("Scientific claim dependencies must be a list")
        if len(scientific) != len(set(scientific)) or not set(scientific).issubset(claim["depends_on"]):
            raise WorkflowError("Scientific claim dependencies must be a unique subset of technical dependencies")
        if profile == "figure-transcription-v1":
            figure = claim.get("figure")
            fields(figure, {"source_path", "transcription_path", "figure_ids"}, "figure identity")
            for key in ("source_path", "transcription_path"):
                if relative(figure[key]) not in pins:
                    raise WorkflowError("Figure source and transcription must be scientifically pinned")
            if figure["source_path"] == figure["transcription_path"]:
                raise WorkflowError("Source and transcription must be distinct inputs")
            figures = figure["figure_ids"]
            if not isinstance(figures, list) or not figures or any(not isinstance(item, str) or not item.strip() for item in figures):
                raise WorkflowError("Exact figure identifiers required")
            if len(figures) != len(set(figures)):
                raise WorkflowError("Duplicate figure identifiers")
        elif "figure" in claim:
            raise WorkflowError("Figure metadata requires the figure-transcription profile")
        fields(claim["roles"], set(roles), "required roles")
        for role in roles:
            endpoint = claim["roles"][role]
            if role not in {"writer", "emitted-file"}:
                fields(endpoint, {"recipe", "module"}, role)
                if endpoint["recipe"] != "module":
                    raise WorkflowError("Module recipe required")
                identifier(endpoint["module"], lean=True)
                if not endpoint["module"].startswith("TetraStereo."):
                    raise WorkflowError("Focused TetraStereo module required")
            elif role == "writer":
                fields(endpoint, {"recipe", "writer", "source_entry", "file_name"}, role)
                if endpoint["recipe"] != "writer":
                    raise WorkflowError("Writer recipe required")
                identifier(endpoint["writer"], lean=True)
                identifier(endpoint["source_entry"], lean=True)
                name_part = endpoint["file_name"]
                if not isinstance(name_part, str) or relative(name_part) != Path(name_part).name or not name_part.endswith(".lean"):
                    raise WorkflowError("Single Lean file name required")
            else:
                fields(endpoint, {"recipe", "theorem"}, role)
                if endpoint["recipe"] != "emitted-file":
                    raise WorkflowError("Exact emitted-file recipe required")
                identifier(endpoint["theorem"], lean=True)
        review = claim["review"]
        review_fields = {"status", "scientific_id", "scope", "records"}
        if not isinstance(review, dict) or not review_fields.issubset(review) or set(review) - review_fields - {"policy"}:
            raise WorkflowError("Unexpected fields in review")
        if review["status"] not in {"UNREVIEWED", "SCOPED_ACCEPTED", "NOT_APPLICABLE"} or not isinstance(review["scope"], str) or not review["scope"].strip():
            raise WorkflowError("Explicit review scope/status required")
        if review["status"] == "NOT_APPLICABLE" and profile != "proof-v1":
            raise WorkflowError("Chemical/figure review cannot be waived")
        if not isinstance(review["records"], dict):
            raise WorkflowError("Review record pins required")
        for file, pin in review["records"].items():
            relative(file)
            validate_hash(pin)
        verify_pins(root, review["records"])
        if review["status"] == "SCOPED_ACCEPTED":
            validate_hash(review["scientific_id"])
            if not review["records"]:
                raise WorkflowError("Accepted scope requires preserved review records")
        elif review["scientific_id"] is not None:
            raise WorkflowError("Unreviewed identity must not assert an adoption")
    order = claim_order(document)
    if set(order) != ids:
        raise WorkflowError("Incomplete claim dependency graph")
    return document


def claim_order(catalog: dict[str, Any]) -> list[str]:
    claims = {claim["id"]: claim for claim in catalog["claims"]}
    state: dict[str, int] = {}
    order: list[str] = []
    def visit(name: str) -> None:
        if name not in claims:
            raise WorkflowError("Unknown claim dependency: " + name)
        if state.get(name) == 1:
            raise WorkflowError("Cyclic claim dependencies")
        if state.get(name) == 2:
            return
        state[name] = 1
        for dependency in sorted(claims[name]["depends_on"]):
            visit(dependency)
        state[name] = 2
        order.append(name)
    for name in sorted(claims):
        visit(name)
    return order


def control_pins(root: Path) -> dict[str, str]:
    files = ["tools/claim_workflow.py", "tools/evidence_cas.py", "tools/build_lean_project_bounded.py"]
    files.extend(str(file.relative_to(root)) for file in sorted((root / "tools/claim_workflow_lib").glob("*.py")))
    return {file: sha(root / file) for file in sorted(files)}


def scientific_id(root: Path, claim: dict[str, Any], dependencies: dict[str, str]) -> str:
    return digest({"science": read_json(root / claim["science"]),
                   "exact_dependencies": claim["scientific_dependencies"],
                   "claim_dependencies": {name: dependencies[name] for name in sorted(claim.get("science_depends_on", claim["depends_on"]))},
                   **({"figure": claim["figure"]} if "figure" in claim else {})})


def module_closures(root: Path, modules: set[str]) -> dict[str, list[str]]:
    sources = bounded.tracked_sources(root)
    names = {bounded.module_name(source) for source in sources}
    # The legacy helper ignores imports outside its tracked set; forbid missing local imports.
    for source in sources:
        for imported in lean_imports((root / source).read_text(encoding="utf-8")):
            if imported.startswith("TetraStereo.") and imported not in names:
                raise WorkflowError("Local import is not tracked: " + imported)
    all_plan = bounded.topological_plan(root, sources)
    return {module: [str(source) for source in bounded.dependency_plan(root, all_plan, [module])]
            for module in sorted(modules)}


def make_plan(root: Path, catalog: dict[str, Any], catalog_path: str = "docs/claims/catalog.json") -> dict[str, Any]:
    from .review import derive_review
    modules = {endpoint["module"] for claim in catalog["claims"] for endpoint in claim["roles"].values()
               if endpoint["recipe"] == "module"}
    closures = module_closures(root, modules)
    controls = control_pins(root)
    ids: dict[str, str] = {}
    claims = {claim["id"]: claim for claim in catalog["claims"]}
    entries = []
    for name in claim_order(catalog):
        claim = claims[name]
        ids[name] = scientific_id(root, claim, ids)
        stages = {}
        for role in roles_for_claim(claim):
            endpoint = claim["roles"][role]
            module = endpoint["module"] if "module" in endpoint else claim["roles"]["compiler"]["module"]
            files = sorted(set(closures[module]) | set(CONTEXT))
            pins = {file: sha(root / file) for file in files}
            predecessors = {previous: stages[previous]["implementation_id"] for previous in PREREQUISITES[role]}
            inherited_roles = {dependency: terminal_role(claims[dependency]) for dependency in claim["depends_on"]}
            inherited = {dependency: next(entry for entry in entries if entry["id"] == dependency)["stages"][inherited_roles[dependency]]["implementation_id"]
                         for dependency in claim["depends_on"]}
            stage = {"role": role, "endpoint": endpoint, "module": module,
                     "modules": [bounded.module_name(Path(file)) for file in closures[module]],
                     "source_pins": pins, "control_pins": controls,
                     "prerequisites": predecessors, "claim_prerequisites": inherited, "claim_prerequisite_roles": inherited_roles,
                     "scientific_id": ids[name]}
            stage["implementation_id"] = digest(stage)
            stages[role] = stage
        review = derive_review(root, claim, ids[name])
        entries.append({"id": name, "title": claim["title"], "profile": claim.get("profile", "family-v1"),
                        "depends_on": claim["depends_on"], "science_depends_on": claim.get("science_depends_on", claim["depends_on"]),
                        "scientific_id": ids[name],
                        "science_pins": {claim["science"]: sha(root / claim["science"]), **claim["scientific_dependencies"]},
                        "review": review, "stages": stages,
                        **({"figure": claim["figure"]} if "figure" in claim else {})})
    result = {"schema": PLAN_SCHEMA, "project_root": str(root), "catalog_sha256": digest(catalog), "catalog_path": relative(catalog_path), "claims": entries}
    result["plan_id"] = digest(result)
    return result


def verify_plan_identity(plan: dict[str, Any]) -> None:
    if plan.get("schema") != PLAN_SCHEMA or plan.get("plan_id") != digest({key: value for key, value in plan.items() if key != "plan_id"}):
        raise WorkflowError("Corrupt plan identity")


def find_stage(plan: dict[str, Any], name: str, role: str) -> tuple[dict[str, Any], dict[str, Any]]:
    for claim in plan["claims"]:
        if claim["id"] == name and role in claim["stages"]:
            return claim, claim["stages"][role]
    raise WorkflowError("Unknown claim/role")


def affected(plan: dict[str, Any], changed: list[str]) -> list[dict[str, str]]:
    paths = {relative(path) for path in changed}
    result = []
    invalid_claims = set()
    for claim in plan["claims"]:
        invalid = set()
        science_changed = bool(paths & claim["science_pins"].keys()) or plan["catalog_path"] in paths
        for role in claim["stages"]:
            stage = claim["stages"][role]
            if (science_changed or paths & (stage["source_pins"].keys() | stage["control_pins"].keys())
                    or invalid & stage["prerequisites"].keys()
                    or invalid_claims & stage["claim_prerequisites"].keys()):
                invalid.add(role)
                result.append({"claim": claim["id"], "role": role})
        if invalid:
            invalid_claims.add(claim["id"])
    return result
