# Finite families of subspaces from sums of tensor powers

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/tensors/article.pdf) · [Statement](Challenge.lean) · [Proof](TetraStereo/Proof.lean) · [Verification](verification/README.md) · [Metadata](formalization.yaml)

Let S be a finite nonempty family of subspaces over any field. For any degree at least the number of inclusion-maximal members of S, the tensor power of C lies in the sum of the tensor powers of the members of S exactly when a member contains C. Two nonempty finite families have identical sums at all positive degrees exactly when their maximal members coincide. The ambient vector space can have arbitrary dimension.

## Scope of the comparison

[Sharp reconstruction from tensor powers and projector moments](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/tensors/article.pdf) · Section 2, finite-family case of Theorem 1 and classification by maximal members

* `Graviterra.TensorDetection.finite_recovery`
* `Graviterra.TensorDetection.finite_classification`

The proof constructs tensor powers as free modules on tuples modulo the multilinearity relations. The empty family and the singleton family consisting of the zero subspace have the same positive-degree record. The sharpness constructions, bounds against unrestricted competitors and projector moment results are outside this comparison.

## Provenance

Adapts TensorDetection using one explicit quotient presentation in both statements. See the [earlier proof source](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/TensorDetection.lean) in Stereolib and the [series](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/README.md) for context. This project contains the Lean 4.37.1 development used for comparison.

The human researcher directed the work. ChatGPT Astra and Codex agents contributed to the mathematics, manuscript and Lean development. The structured author and maintainer fields identify the human contributor. The automation section gives the AI disclosure.

## Verification status

Local Comparator accepted the statements and proofs, checked the permitted axioms and reported success for Lean, NanoDa and con-ron. Challenge.lean contains deliberate statement holes. Solution.lean imports the complete proof module. See the [report](verification/report.json) and [checksums](SHA256SUMS). Registry review and human peer review are separate steps.
