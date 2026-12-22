# Weighted paths, joint margins and integer delay

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Collection](../README.md) · [Manuscript](../delay/article.pdf) · [Registration overview](README.md) · [Source checksums](delay.sha256)

## Verified Lean 4.37.1 project

[0f6ecbfe7dde8c6d9e5418bddc6a0913eb4c493d](https://github.com/graviterra/mathematics/tree/0f6ecbfe7dde8c6d9e5418bddc6a0913eb4c493d)

[Statement](https://github.com/graviterra/mathematics/blob/0f6ecbfe7dde8c6d9e5418bddc6a0913eb4c493d/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/0f6ecbfe7dde8c6d9e5418bddc6a0913eb4c493d/TetraStereo/Proof.lean) · [Metadata](https://github.com/graviterra/mathematics/blob/0f6ecbfe7dde8c6d9e5418bddc6a0913eb4c493d/formalization.yaml) · [Comparison](https://github.com/graviterra/mathematics/blob/0f6ecbfe7dde8c6d9e5418bddc6a0913eb4c493d/verification/report.json) · [Source archive](https://github.com/graviterra/mathematics/archive/0f6ecbfe7dde8c6d9e5418bddc6a0913eb4c493d.zip)

**Theorem 1, the ordered construction in Section 2 and the integer target bound in Section 11**

Fix a finite nonempty vertex set with symmetric nonnegative integer weights and zero diagonal. A probe has gains at most one and can be positive on at most one vertex. For each pair no word of length at most its weight plus one wins on both vertices. Let P be the minimum over vertex orders of the sum of weights of increasing paths, including singleton paths. The optimal simultaneous margin of a distribution on probes is exactly 1/P. The proof gives an attaining table and a dual bound for every competing table. Strict wins take at least P probes for row-constant positive gains. Without this restriction the lower bound is tP when every score must be at least a natural number t.

* `Graviterra.Delay.graph_margin`

The explicit ordered word gives unit score at every vertex. Repeating it t times gives the matching integral upper bound. The strict-positive lower bound for unequal gains on arbitrary graphs remains open. The forest theorem and the obstruction to integer splits are outside this comparison.

Local Comparator accepted the independent statement comparison, axiom check and all three kernel checks. This record contains no Palomar registration.

## Earlier Lean 4.28.0 research targets

Include the upper cap on gains, fixed rivals, repeated tests, symmetric integer weights and the exact distinction between real frequencies and integer words. State the gap dichotomy as a disjunction.

The following list records the earlier research plan. Its declarations can differ in formulation and scope from the checked statements above.

| Existing declaration | Exact source | Local dependency count including target |
|---|---|---:|
| `Replication.GraphMargin.graph_margin` | [GraphMargin, line 22](../research/graph-margin/TetraStereo/Replication/GraphMargin.lean#L22) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/GraphMargin.lean#L22) | 20 |
| `Replication.GraphMargin.graph_delay` | [GraphMargin, line 88](../research/graph-margin/TetraStereo/Replication/GraphMargin.lean#L88) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/GraphMargin.lean#L88) | 20 |
| `Replication.GraphMargin.odd_cycle_delay` | [SplitExact, line 15](../research/delay-dichotomy/TetraStereo/Replication/SplitExact.lean#L15) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/SplitExact.lean#L15) | 23 |
| `Replication.GraphMargin.heavy_edge_delay` | [SplitHeavy, line 17](../research/delay-dichotomy/TetraStereo/Replication/SplitHeavy.lean#L17) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/SplitHeavy.lean#L17) | 22 |
| `Replication.GraphMargin.gap_dichotomy` | [SplitDichotomy, line 90](../research/delay-dichotomy/TetraStereo/Replication/SplitDichotomy.lean#L90) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/SplitDichotomy.lean#L90) | 12 |
| `Replication.GraphMargin.DelayCover.unrestricted_iff` | [DelayTrade, line 58](../research/graph-margin/TetraStereo/Replication/DelayTrade.lean#L58) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/DelayTrade.lean#L58) | 17 |
| `Replication.GraphMargin.graph_extrema` | [GraphExtrema, line 60](../research/graph-margin/TetraStereo/Replication/GraphExtrema.lean#L60) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/GraphExtrema.lean#L60) | 21 |
| `Replication.GraphMargin.Pentagon.example_value` | [GraphPentagon, line 57](../research/graph-margin/TetraStereo/Replication/GraphPentagon.lean#L57) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/GraphPentagon.lean#L57) | 23 |

## Source inventory

The union of local dependencies contains **54 modules** and 5,672 lines on Lean 4.28.0, counted once each. The [checksums](delay.sha256) use repository-root paths. Some dependencies serve several papers. The index covers the selected statements, so additional examples and lemmas may be outside this list.
