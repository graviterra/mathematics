# Scalar exchange in the seven-reading Gaussian geometry

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Collection](../README.md) · [Manuscript](../exchange/article.pdf) · [Registration overview](README.md) · [Source checksums](exchange.sha256)

## Verified Lean 4.37.1 project

[fa910acc8b7fe69b9bc1b9d01f357b4e6d05b554](https://github.com/graviterra/mathematics/tree/fa910acc8b7fe69b9bc1b9d01f357b4e6d05b554)

[Statement](https://github.com/graviterra/mathematics/blob/fa910acc8b7fe69b9bc1b9d01f357b4e6d05b554/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/fa910acc8b7fe69b9bc1b9d01f357b4e6d05b554/TetraStereo/Proof.lean) · [Metadata](https://github.com/graviterra/mathematics/blob/fa910acc8b7fe69b9bc1b9d01f357b4e6d05b554/formalization.yaml) · [Comparison](https://github.com/graviterra/mathematics/blob/fa910acc8b7fe69b9bc1b9d01f357b4e6d05b554/verification/report.json) · [Source archive](https://github.com/graviterra/mathematics/archive/fa910acc8b7fe69b9bc1b9d01f357b4e6d05b554.zip)

**Section 4, Projected specialization, algebraic estimate and equality case**

Let A and J map a vector space X to Y, and let B map X to Z over the same field. At a scalar a observe only the B-image of the kernel of A − aJ. Suppose this projected rank agrees with its reference value along an infinite injective sequence. Under explicit monotonicity, closure and rank-nullity hypotheses, the sum of the absolute deviations over any finite set of parameters is at most the rank of the image of J. The estimate is attained when A equals J, B and J have the same kernel, the reference differs from one and the sample contains one.

* `Graviterra.Exchange.projected_specialization`

The comparison proves the linear algebra estimate under the displayed hypotheses. In the Gaussian application X is the constrained domain, J is the input projection, B is the readout and the field contains the shear. The arithmetic field action, the calibration sequence and the involution exchanging the shear with a scalar require additional arguments.

Local Comparator accepted the independent statement comparison, axiom check and all three kernel checks. This record contains no Palomar registration.

## Earlier Lean 4.28.0 research targets

Give the arithmetic quotient, all named relations and the cofinal ultrafilter as part of the statement. Separate maximal distance in a fixed realization from exchange by an observation-preserving involution.

The following list records the earlier research plan. Its declarations can differ in formulation and scope from the checked statements above.

| Existing declaration | Exact source | Local dependency count including target |
|---|---|---:|
| `Graviterra.Gaussian.Seven.main` | [ScalarIntrinsic, line 69](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/ScalarIntrinsic.lean#L69) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/ScalarIntrinsic.lean#L69) | 84 |
| `Graviterra.Gaussian.ordinary_gap` | [ScalarMaximal, line 48](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/ScalarMaximal.lean#L48) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/ScalarMaximal.lean#L48) | 78 |

## Source inventory

The union of local dependencies contains **84 modules** and 10,654 lines on Lean 4.28.0, counted once each. The [checksums](exchange.sha256) use repository-root paths. Some dependencies serve several papers. The index covers the selected statements, so additional examples and lemmas may be outside this list.
