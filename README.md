# Complementary graphs under rational power substitution

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/probe/article.pdf) · [Statement](Challenge.lean) · [Proof](TetraStereo/Proof.lean) · [Verification](verification/README.md) · [Metadata](formalization.yaml)

Let L be the fraction field of K[X]. Suppose an additive isomorphism of nonzero L-vector spaces respects constants and intertwines X with its e-th power for an integer e greater than one. Multiply both coordinates of its graph by the same nonzero element of L. Two such images agree exactly when the ratio of the multipliers lies in K. Otherwise they have zero intersection and span the whole product.

## Scope of the comparison

[One subspace detects a hidden rational function](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/probe/article.pdf) · Theorem 1, the algebraic graph code

* `Graviterra.Probe.graph_code`

The additive isomorphism and the intertwining identities are hypotheses. Constructing a Gaussian realization, assigning ranks and proving a sharp error threshold require separate arguments.

## Provenance

Develops the fraction-field and graph arguments of the ProbeRational development for a general power substitution. See the [earlier proof source](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/ProbeRational.lean) in Stereolib and the [series](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/README.md) for context. This project contains the Lean 4.37.1 development used for comparison.

The human researcher directed the work. ChatGPT Astra and Codex agents contributed to the mathematics, manuscript and Lean development. The structured author and maintainer fields identify the human contributor. The automation section gives the AI disclosure.

## Verification status

Local Comparator accepted the statements and proofs, checked the permitted axioms and reported success for Lean, NanoDa and con-ron. Challenge.lean contains deliberate statement holes. Solution.lean imports the complete proof module. See the [report](verification/report.json) and [checksums](SHA256SUMS). Registry review and human peer review are separate steps.
