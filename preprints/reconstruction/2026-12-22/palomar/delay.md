# Weighted paths, joint margins and integer delay

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Collection](../README.md) · [Manuscript](../delay/article.pdf) · [Registration overview](README.md) · [Source checksums](delay.sha256)

## Proposed scope

Include the upper cap on gains, fixed rivals, repeated tests, symmetric integer weights and the exact distinction between real frequencies and integer words. State the gap dichotomy as a disjunction.

These are target declarations in the existing archive. The numbered manuscript arguments can use different proofs. This file records source material for a future independent Challenge.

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

The future submission needs an isolated project, a supported toolchain, explicit module visibility, a separately stated Challenge and a tested Solution. The source paths here identify the current implementations before migration.
