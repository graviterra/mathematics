# One more copy. How independent tests reveal hidden generators

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Collection](../README.md) · [Manuscript](../composition/article.pdf) · [Registration overview](README.md) · [Source checksums](composition.sha256)

## Verified Lean 4.37.1 project

[96a404ede3e435c7c9283b697e684f84f252959a](https://github.com/graviterra/mathematics/tree/96a404ede3e435c7c9283b697e684f84f252959a)

[Statement](https://github.com/graviterra/mathematics/blob/96a404ede3e435c7c9283b697e684f84f252959a/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/96a404ede3e435c7c9283b697e684f84f252959a/TetraStereo/Proof.lean) · [Metadata](https://github.com/graviterra/mathematics/blob/96a404ede3e435c7c9283b697e684f84f252959a/formalization.yaml) · [Comparison](https://github.com/graviterra/mathematics/blob/96a404ede3e435c7c9283b697e684f84f252959a/verification/report.json) · [Source archive](https://github.com/graviterra/mathematics/archive/96a404ede3e435c7c9283b697e684f84f252959a.zip)

**Classification and least generators, page 2**

For a closure operator on finite subsets, anti-exchange is equivalent to the existence of a least generator for each closed set. For a finite ground set on which the empty set is closed, anti-exchange is also equivalent to realization by a separated integral score table. Each word repeats tests while keeping the candidate fixed. The same table recovers the closure both on one-letter tests and on all finite words.

* `Replication.antiExchange_iff_leastBases`
* `Replication.independent_iff_antiExchange`

The first statement uses finite subsets and permits an infinite ground type. The realization statement adds a finite ground type and an empty closed set. Additive scores are exponentiated with base two, preserving comparisons and changing addition into multiplication. These equivalences do not include the finite-budget estimates in the paper.

Local Comparator accepted the independent statement comparison, axiom check and all three kernel checks. This record contains no Palomar registration.

## Earlier Lean 4.28.0 research targets

State finiteness, closure axioms, empty closure of the empty set and the score model before comparing the anti-exchange and representation properties. Keep quantitative claims separate from this target.

The following list records the earlier research plan. Its declarations can differ in formulation and scope from the checked statements above.

| Existing declaration | Exact source | Local dependency count including target |
|---|---|---:|
| `Replication.independent_iff_antiExchange` | [Realize, line 103](../research/replication-reconstruction/lean/TetraStereo/Replication/Realize.lean#L103) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/Realize.lean#L103) | 4 |
| `Replication.antiExchange_iff_leastBases` | [Basis, line 106](../research/replication-reconstruction/lean/TetraStereo/Replication/Basis.lean#L106) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/Basis.lean#L106) | 1 |

## Source inventory

The union of local dependencies contains **4 modules** and 446 lines on Lean 4.28.0, counted once each. The [checksums](composition.sha256) use repository-root paths. Some dependencies serve several papers. The index covers the selected statements, so additional examples and lemmas may be outside this list.
