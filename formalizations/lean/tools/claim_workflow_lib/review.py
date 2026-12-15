"""Canonical scientific questions and exact reuse of preserved human/source decisions.

This module records no new judgments. In particular, a catalog status string is not evidence.
The supported historical adapter checks the human, contract and successor adoption records
against each other and the original eight-row input matrix and pinned scientific sources.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from evidence_cas import regular_bytes
from .common import WorkflowError, digest, read_json, relative, sha, validate_hash, verify_pins

EIGHT_DIRECTORY = "docs/review/decisions/eight-member-parity-2026-10-09"
PACKET_DIRECTORY = "docs/universal-proof/human-review/eight-member-parity-2026-10-08/technical-review-01"
ROW_FIELDS = ("row_id", "smiles", "smiles_sha256", "markers", "arm_descriptors", "central_outcome", "human_decision")


def _require(condition: bool, explanation: str) -> None:
    if not condition:
        raise WorkflowError("Preserved review: " + explanation)


def _binding(root: Path, record: dict[str, Any], pins: dict[str, str]) -> dict[str, Any]:
    _require(isinstance(record, dict), "missing file binding")
    path = relative(record["path"])
    expected = validate_hash(record["sha256"])
    _require(sha(root / path) == expected, "changed bound record: " + path)
    if "bytes" in record:
        _require(type(record["bytes"]) is int and len(regular_bytes(root / path)) == record["bytes"], "wrong byte count")
    if path in pins:
        _require(pins[path] == expected, "conflicting file bindings")
    pins[path] = expected
    return record


def validate_fixed_eight(root: Path, claim: dict[str, Any]) -> dict[str, Any]:
    """Validate original record semantics without replaying historical builds or widening scope."""
    review = claim["review"]
    paths = {kind: EIGHT_DIRECTORY + "/" + name for kind, name in (
        ("human", "HUMAN_DECISIONS_01.json"), ("contract", "CONTRACT_VALIDATION_01.json"),
        ("adoption", "MAINTAINER_ADOPTION_01.json"))}
    _require(claim["id"] == "parsed-parity", "fixed-eight adapter cannot approve another claim")
    _require(set(review["records"]) == set(paths.values()), "three exact decision records required")
    verify_pins(root, review["records"])
    pins = dict(review["records"])
    human, contract, adoption = (read_json(root / paths[kind]) for kind in ("human", "contract", "adoption"))
    _require(human["schema"] == "eight-family-review-proposal-v1", "wrong human record schema")
    _require(contract["schema"] == "tetrastereo.eight-family-local-review-contract-validation.v1", "wrong contract schema")
    _require(adoption["schema"] == "tetrastereo.eight-family-local-maintainer-adoption.v1", "wrong adoption schema")
    for record, expected in ((contract["human_record"], paths["human"]),
                             (adoption["human_record"], paths["human"]),
                             (adoption["contract_validation"], paths["contract"])):
        _require(_binding(root, record, pins)["path"] == expected, "incorrect predecessor record")
    identity = human["reviewer_identity"]
    _require(isinstance(identity, str) and bool(identity.strip()), "reviewer identity missing")
    _require(identity == contract["reviewer"]["identity"] == adoption["authorizing_maintainer_and_human_reviewer"], "reviewer identities disagree")
    _require(human["source_fidelity_evidence_accepted"] is True and human["source_inspection_by_reviewer_confirmed"] is True,
             "source acceptance/inspection attestation missing")
    _require(contract["contract_validation_performed"] is True and contract["source_acceptance"]["accepted"] is True,
             "separate contract/source validation missing")
    _require(adoption["local_maintainer_adoption_created"] is True and adoption["contract_validation_performed"] is True,
             "successor local adoption missing")
    for record in (contract, adoption):
        _require(record["programme_formal_source_approval_created"] is False and record["universal_authority_established"] is False,
                 "scoped review cannot assert global authority")
    _require(adoption["review_arrangement"]["unaffiliated_third_party_independence_claimed"] is False,
             "preserve disclosed project relationship")
    superseded = adoption["supersedes_pending_local_adoption_disposition_in"]
    _require(any(item.get("path") == paths["human"] and item.get("sha256") == pins[paths["human"]]
                 for item in superseded), "adoption does not explicitly supersede the human record's pending disposition")
    manifest_path = _binding(root, adoption["technical_packet_manifest"], pins)["path"]
    _require(manifest_path == PACKET_DIRECTORY + "/MANIFEST.json", "wrong technical packet")
    _require(human["technical_packet_manifest_sha256"] == pins[manifest_path], "human/packet binding differs")
    manifest = read_json(root / manifest_path)
    matrix_path = PACKET_DIRECTORY + "/REVIEW_MATRIX.json"
    matrix_binding = {"path": matrix_path, **manifest["files"]["REVIEW_MATRIX.json"]}
    _binding(root, matrix_binding, pins)
    matrix = read_json(root / matrix_path)
    _require(human["binding_digest"] == contract["binding_digest"] == adoption["binding_digest"] == matrix["binding_digest"],
             "input binding digests disagree")
    rows = human["rows"]
    expected_ids = ["P" + str(index) for index in range(1, 9)]
    _require(isinstance(rows, list) and [row.get("row_id") for row in rows] == expected_ids, "exact ordered P1-P8 coverage required")
    _require([row["row_id"] for row in matrix["rows"]] == expected_ids, "matrix row coverage differs")
    _require(adoption["adopted_rows"] == expected_ids and set(adoption["outcomes"]) == set(expected_ids), "adoption row coverage differs")
    normalized = []
    for row, original in zip(rows, matrix["rows"]):
        _require(row["human_decision"] == "accepted", "missing actual accepted row judgment")
        _require(hashlib.sha256(row["smiles"].encode()).hexdigest() == row["smiles_sha256"], "SMILES bytes/hash differ")
        for field in ("row_id", "smiles", "smiles_sha256", "markers"):
            _require(row[field] == original[field], "human row differs from exact input matrix: " + field)
        expected_arms = {"left": original["arm_descriptors"]["2"], "right": original["arm_descriptors"]["7"]}
        _require(row["arm_descriptors"] == expected_arms, "arm outcome differs from original matrix")
        expected_center = original["derived_central_descriptor"] or "no assignment"
        _require(row["central_outcome"] == expected_center, "central outcome differs from original matrix")
        for field in ("written_order_assessment", "pseudoasymmetry_assessment", "nonassignment_assessment", "rationale_and_authority_references"):
            _require(isinstance(row[field], str) and bool(row[field].strip()), "row judgment/rationale missing")
        references = row["rationale_and_authority_references"]
        _require("IUPAC" in references and "Daylight" in references, "row authority references missing")
        _require(adoption["outcomes"][row["row_id"]] == {"arm_descriptors": row["arm_descriptors"], "central_outcome": row["central_outcome"]},
                 "adopted outcome differs from human judgment")
        normalized.append({field: row[field] for field in ROW_FIELDS})
    _require(normalized == contract["row_checks"]["accepted_rows"], "contract rows differ from human record")
    rows_hash = hashlib.sha256(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    _require(rows_hash == contract["row_checks"]["accepted_rows_canonical_sha256"] == adoption["accepted_rows_canonical_sha256"],
             "accepted row digest differs")
    sources = adoption["adopted_scope"]["sources"]
    source_pins = {}
    for source in sources:
        path = _binding(root, source, pins)["path"]
        _require(path.startswith(PACKET_DIRECTORY + "/sources/"), "source outside original packet")
        local = path.removeprefix(PACKET_DIRECTORY + "/")
        _require(manifest["files"][local]["sha256"] == source["sha256"], "source differs from original packet")
        source_pins[path] = source["sha256"]
    rows_path = "docs/claims/science/parsed-parity-exact-rows.json"
    _require(read_json(root / rows_path) == rows, "declared scientific rows differ from preserved human input judgments")
    source_pins[rows_path] = sha(root / rows_path)
    pins[rows_path] = source_pins[rows_path]
    _require(source_pins == claim["scientific_dependencies"], "scientific source bindings differ from scoped adoption")
    return {"human_status": "SCOPED_ACCEPTED", "source_status": "SCOPED_ACCEPTED", "adoption_status": "LOCAL_SCOPED_ADOPTED",
            "reviewer": identity, "rows": expected_ids, "accepted_rows_sha256": rows_hash,
            "evidence_pins": pins, "global_source_approval": False, "new_adoption_created": False,
            "superseded_historical_pending_adoption": human["formal_adoption_created"] is False}


def derive_review(root: Path, claim: dict[str, Any], scientific_id: str) -> dict[str, Any]:
    review = claim["review"]
    result = {**review, "effective_status": "UNREVIEWED", "human_status": "UNREVIEWED",
              "source_status": "UNREVIEWED", "adoption_status": "NOT_ADOPTED", "evidence_pins": dict(review["records"]),
              "global_source_approval": False, "new_adoption_created": False}
    if claim.get("profile", "family-v1") == "proof-v1":
        result.update(effective_status="NOT_APPLICABLE", human_status="NOT_APPLICABLE",
                      source_status="NOT_APPLICABLE", adoption_status="NOT_APPLICABLE")
        return result
    if review["status"] != "SCOPED_ACCEPTED":
        return result
    if review["scientific_id"] != scientific_id:
        result["effective_status"] = "REVIEW_SCOPE_CHANGED"
        return result
    if review.get("policy") != "fixed-eight-records-v1":
        result["effective_status"] = "REVIEW_EVIDENCE_UNVERIFIED"
        return result
    result.update(validate_fixed_eight(root, claim))
    result["effective_status"] = "SCOPED_ACCEPTED"
    return result


def review_tasks(plan: dict[str, Any], selected: set[str] | None = None) -> list[dict[str, Any]]:
    """Stable tasks arise from scientific identities/figure identities, never agent-output counts."""
    tasks = []
    for claim in plan["claims"]:
        if selected is not None and claim["id"] not in selected:
            continue
        if claim["profile"] == "proof-v1":
            continue
        review = claim["review"]
        if review["effective_status"] == "SCOPED_ACCEPTED":
            continue
        subjects = claim.get("figure", {}).get("figure_ids", [claim["id"]])
        for subject in subjects:
            kinds = ("figure-transcription",) if claim["profile"] == "figure-transcription-v1" else ("chemical-interpretation", "source-fidelity")
            for kind in kinds:
                identity = {"scientific_id": claim["scientific_id"], "subject": subject, "kind": kind}
                tasks.append({"id": digest(identity), **identity, "claim": claim["id"],
                              "status": "OPEN", "scope": review["scope"],
                              "question": "Record a real reviewer's judgment for this exact " + kind + " scope.",
                              "depends_on_scientific_claims": claim["science_depends_on"],
                              "evidence_pins": claim["science_pins"]})
        identity = {"scientific_id": claim["scientific_id"], "subject": claim["id"], "kind": "scoped-adoption"}
        tasks.append({"id": digest(identity), **identity, "claim": claim["id"], "status": "WAITING_FOR_HUMAN_SOURCE_REVIEW",
                      "scope": review["scope"], "question": "Record separate maintainer adoption after the required exact-scope judgments."})
    return tasks


def acceptance(plan: dict[str, Any], status: dict[str, Any], selected: set[str] | None = None) -> dict[str, Any]:
    known = {claim["id"] for claim in plan["claims"]}
    requested = known if selected is None else selected
    if not requested or requested - known:
        raise WorkflowError("Nonempty known claim selection required")
    rows = [row for row in status["claims"] if row["id"] in requested]
    if {row["id"] for row in rows} != requested or any(row["technical_status"] != "ACCEPTED" for row in rows):
        raise WorkflowError("Every selected claim needs every current role in its registered profile and valid dependency receipts")
    by_id = {claim["id"]: claim for claim in plan["claims"]}
    result = {"schema": "tetrastereo.claim-technical-acceptance.v2", "status": "TECHNICAL_ACCEPTED",
              "plan_id": plan["plan_id"], "project_root": plan["project_root"],
              "scope": "Exact registered technical claims; human judgments, source fidelity and local adoption remain distinct.",
              "claims": [{**row, "profile": by_id[row["id"]]["profile"], "review": by_id[row["id"]]["review"]} for row in rows],
              "review_tasks": review_tasks(plan, requested), "new_human_judgment_created": False,
              "new_adoption_created": False, "global_source_approval_created": False, "release_certification_created": False}
    result["acceptance_id"] = digest(result)
    return result
