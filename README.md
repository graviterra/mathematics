# Independent score composition, anti-exchange and least generators

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Statement](Challenge.lean) · [Proof](TetraStereo/Proof.lean) · [Verification](verification/README.md) · [Metadata](formalization.yaml)

For a closure operator on finite subsets, anti-exchange is equivalent to the existence of a least generator for each closed set. For a finite ground set on which the empty set is closed, anti-exchange is also equivalent to realization by a separated integral score table. Each word repeats tests while keeping the candidate fixed. The same table recovers the closure both on one-letter tests and on all finite words.

## Scope of the comparison

[One more copy. How independent tests reveal hidden generators](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/composition/article.pdf) · Classification and least generators, page 2

* `Replication.antiExchange_iff_leastBases`
* `Replication.independent_iff_antiExchange`

The first statement uses finite subsets and permits an infinite ground type. The realization statement adds a finite ground type and an empty closed set. Additive scores are exponentiated with base two, preserving comparisons and changing addition into multiplication. These equivalences do not include the finite-budget estimates in the paper.

## Provenance

Adapts the Graviterra Basis, Ranking, Amplify and Realize proof development. The representation and least-generator equivalence have classical antecedents, including Richter and Rogers, and Kempner and Levit, as discussed in the manuscript. No priority claim is made here. See the [earlier proof source](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/Realize.lean) in Stereolib and the [series](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/README.md) for context. This project contains the Lean 4.37.1 development used for comparison.

The human researcher directed the work. ChatGPT Astra and Codex agents contributed to the mathematics, manuscript and Lean development. The structured author and maintainer fields identify the human contributor. The automation section gives the AI disclosure.

## Verification status

Local Comparator accepted the statements and proofs, checked the permitted axioms and reported success for Lean, NanoDa and con-ron. Challenge.lean contains deliberate statement holes. Solution.lean imports the complete proof module. See the [report](verification/report.json) and [checksums](SHA256SUMS). Registry review and human peer review are separate steps.
