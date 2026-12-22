# Sharp reconstruction from tensor powers and projector moments

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Collection](../README.md) · [Manuscript](../tensors/article.pdf) · [Registration overview](README.md) · [Source checksums](tensors.sha256)

## Proposed scope

Separate the field-independent subspace order theorem from the real projector statement. State support bounds, finite index hypotheses and the convention distinguishing an empty family from a singleton zero subspace.

These are target declarations in the existing archive. The numbered manuscript arguments can use different proofs. This file records source material for a future independent Challenge.

| Existing declaration | Exact source | Local dependency count including target |
|---|---|---:|
| `Graviterra.TensorDetection.finite_classification` | [TensorDetection, line 80](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/TensorDetection.lean#L80) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/TensorDetection.lean#L80) | 5 |
| `Graviterra.TensorDetection.two_families` | [TensorDetectionTwoFamilies, line 57](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/TensorDetectionTwoFamilies.lean#L57) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/TensorDetectionTwoFamilies.lean#L57) | 7 |
| `Graviterra.TensorDetection.Law.Projection.operator_recovery` | [TensorDetectionOperator, line 84](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/TensorDetectionOperator.lean#L84) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/TensorDetectionOperator.lean#L84) | 10 |
| `Graviterra.TensorDetection.Law.Projection.prescribed` | [TensorDetectionLawSharp, line 21](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/TensorDetectionLawSharp.lean#L21) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/TensorDetectionLawSharp.lean#L21) | 11 |

## Source inventory

The union of local dependencies contains **20 modules** and 1,644 lines on Lean 4.28.0, counted once each. The [checksums](tensors.sha256) use repository-root paths. Some dependencies serve several papers. The index covers the selected statements, so additional examples and lemmas may be outside this list.

The future submission needs an isolated project, a supported toolchain, explicit module visibility, a separately stated Challenge and a tested Solution. The source paths here identify the current implementations before migration.
