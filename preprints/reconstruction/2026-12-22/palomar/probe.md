# One subspace detects a hidden rational function

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Collection](../README.md) · [Manuscript](../probe/article.pdf) · [Registration overview](README.md) · [Source checksums](probe.sha256)

## Verified Lean 4.37.1 project

[0d26e67c32f6212040c60870f96f7b9da27db3d1](https://github.com/graviterra/mathematics/tree/0d26e67c32f6212040c60870f96f7b9da27db3d1)

[Statement](https://github.com/graviterra/mathematics/blob/0d26e67c32f6212040c60870f96f7b9da27db3d1/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/0d26e67c32f6212040c60870f96f7b9da27db3d1/TetraStereo/Proof.lean) · [Metadata](https://github.com/graviterra/mathematics/blob/0d26e67c32f6212040c60870f96f7b9da27db3d1/formalization.yaml) · [Comparison](https://github.com/graviterra/mathematics/blob/0d26e67c32f6212040c60870f96f7b9da27db3d1/verification/report.json) · [Source archive](https://github.com/graviterra/mathematics/archive/0d26e67c32f6212040c60870f96f7b9da27db3d1.zip)

**Theorem 1, the algebraic graph code**

Let L be the fraction field of K[X]. Suppose an additive isomorphism of nonzero L-vector spaces respects constants and intertwines X with its e-th power for an integer e greater than one. Multiply both coordinates of its graph by the same nonzero element of L. Two such images agree exactly when the ratio of the multipliers lies in K. Otherwise they have zero intersection and span the whole product.

* `Graviterra.Probe.graph_code`

The additive isomorphism and the intertwining identities are hypotheses. Constructing a Gaussian realization, assigning ranks and proving a sharp error threshold require separate arguments.

Local Comparator accepted the independent statement comparison, axiom check and all three kernel checks. This record contains no Palomar registration.

## Earlier Lean 4.28.0 research targets

State projective comparison using the image subspace, including both coefficient actions and the invariance of all previous observations. Give the general coefficient result its centrality hypothesis.

The following list records the earlier research plan. Its declarations can differ in formulation and scope from the checked statements above.

| Existing declaration | Exact source | Local dependency count including target |
|---|---|---:|
| `Graviterra.Probe.seven_probe` | [ProbeSeven, line 69](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/ProbeSeven.lean#L69) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/ProbeSeven.lean#L69) | 113 |
| `Graviterra.Probe.universal` | [ProbeUniversal, line 23](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/ProbeUniversal.lean#L23) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/ProbeUniversal.lean#L23) | 125 |
| `Graviterra.Probe.gaussian_spectrum` | [ProbeSpectrum, line 56](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/ProbeSpectrum.lean#L56) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/ProbeSpectrum.lean#L56) | 70 |

## Source inventory

The union of local dependencies contains **153 modules** and 17,469 lines on Lean 4.28.0, counted once each. The [checksums](probe.sha256) use repository-root paths. Some dependencies serve several papers. The index covers the selected statements, so additional examples and lemmas may be outside this list.
