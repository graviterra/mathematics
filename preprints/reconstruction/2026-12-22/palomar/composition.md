# One more copy. How independent tests reveal hidden generators

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Collection](../README.md) · [Manuscript](../composition/article.pdf) · [Registration overview](README.md) · [Source checksums](composition.sha256)

## Proposed scope

State finiteness, closure axioms, empty closure of the empty set and the score model before comparing the anti-exchange and representation properties. Keep quantitative claims separate from this target.

These are target declarations in the existing archive. The numbered manuscript arguments can use different proofs. This file records source material for a future independent Challenge.

| Existing declaration | Exact source | Local dependency count including target |
|---|---|---:|
| `Replication.independent_iff_antiExchange` | [Realize, line 103](../research/replication-reconstruction/lean/TetraStereo/Replication/Realize.lean#L103) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/Realize.lean#L103) | 4 |
| `Replication.antiExchange_iff_leastBases` | [Basis, line 106](../research/replication-reconstruction/lean/TetraStereo/Replication/Basis.lean#L106) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication/Basis.lean#L106) | 1 |

## Source inventory

The union of local dependencies contains **4 modules** and 446 lines on Lean 4.28.0, counted once each. The [checksums](composition.sha256) use repository-root paths. Some dependencies serve several papers. The index covers the selected statements, so additional examples and lemmas may be outside this list.

The future submission needs an isolated project, a supported toolchain, explicit module visibility, a separately stated Challenge and a tested Solution. The source paths here identify the current implementations before migration.
