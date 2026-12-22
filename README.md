# Optimal joint margins under weighted pairwise exclusions

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Statement](Challenge.lean) · [Proof](TetraStereo/Proof.lean) · [Verification](verification/README.md) · [Metadata](formalization.yaml)

Fix a finite nonempty vertex set with symmetric nonnegative integer weights and zero diagonal. A probe has gains at most one and can be positive on at most one vertex. For each pair no word of length at most its weight plus one wins on both vertices. Let P be the minimum over vertex orders of the sum of weights of increasing paths, including singleton paths. The optimal simultaneous margin of a distribution on probes is exactly 1/P. The proof gives an attaining table and a dual bound for every competing table. Strict wins take at least P probes for row-constant positive gains. Without this restriction the lower bound is tP when every score must be at least a natural number t.

## Scope of the comparison

[Weighted paths, joint margins and integer delay](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/delay/article.pdf) · Theorem 1, the ordered construction in Section 2 and the integer target bound in Section 11

* `Graviterra.Delay.graph_margin`

The explicit ordered word gives unit score at every vertex. Repeating it t times gives the matching integral upper bound. The strict-positive lower bound for unequal gains on arbitrary graphs remains open. The forest theorem and the obstruction to integer splits are outside this comparison.

## Provenance

Reorganizes the GraphMargin dependency chain and the GraphExtrema target bound in one module. It expresses probability vectors by nonnegativity and a sum of one. See the [earlier proof source](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/GraphExtrema.lean) in Stereolib and the [series](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/README.md) for context. This project contains the Lean 4.37.1 development used for comparison.

The human researcher directed the work. ChatGPT Astra and Codex agents contributed to the mathematics, manuscript and Lean development. The structured author and maintainer fields identify the human contributor. The automation section gives the AI disclosure.

## Verification status

Local Comparator accepted the statements and proofs, checked the permitted axioms and reported success for Lean, NanoDa and con-ron. Challenge.lean contains deliberate statement holes. Solution.lean imports the complete proof module. See the [report](verification/report.json) and [checksums](SHA256SUMS). Registry review and human peer review are separate steps.
