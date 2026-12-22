# Prediction and fractional degree in Gaussian rank geometry

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Collection](../README.md) · [Manuscript](../prediction/article.pdf) · [Registration overview](README.md) · [Source checksums](prediction.sha256)

## Verified Lean 4.37.1 project

[b08cfb343ef678737d0dae3be927ccf8454b0598](https://github.com/graviterra/mathematics/tree/b08cfb343ef678737d0dae3be927ccf8454b0598)

[Statement](https://github.com/graviterra/mathematics/blob/b08cfb343ef678737d0dae3be927ccf8454b0598/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/b08cfb343ef678737d0dae3be927ccf8454b0598/TetraStereo/Proof.lean) · [Metadata](https://github.com/graviterra/mathematics/blob/b08cfb343ef678737d0dae3be927ccf8454b0598/formalization.yaml) · [Comparison](https://github.com/graviterra/mathematics/blob/b08cfb343ef678737d0dae3be927ccf8454b0598/verification/report.json) · [Source archive](https://github.com/graviterra/mathematics/archive/b08cfb343ef678737d0dae3be927ccf8454b0598.zip)

**Sections 10–11, the sharp band and the analytic consequences of the two-share formula**

Consider a convex, nondecreasing, 1-Lipschitz real function that vanishes through one and takes the values max(5n/6 − 2, 0) at positive integers n. The possible parameters a for which its zeros are precisely the x satisfying ax ≤ 1 form the interval [5/12, 1/2]. We determine every feasible value at each real argument. The widest gap between the envelopes is 1/5, attained only at 12/5. An explicit family of sums of two positive parts attains every point of this band. For this family the reading at 12/5 recovers a.

* `Graviterra.Prediction.sharp_band`

The comparison concerns real convex functions. The operator realization of these functions, their prediction interpretation and the Gaussian conjugacies lie outside this statement. The formula recovering a from one sample is asserted for the explicit family.

Local Comparator accepted the independent statement comparison, axiom check and all three kernel checks. This record contains no Palomar registration.

## Earlier Lean 4.28.0 research targets

Specify admissible operators and the shared diagram. Register uniqueness of the marked law separately from the two concrete measures. The full-space extension stays outside this claim.

The following list records the earlier research plan. Its declarations can differ in formulation and scope from the checked statements above.

| Existing declaration | Exact source | Local dependency count including target |
|---|---|---:|
| `Graviterra.Gaussian.Seven.marked` | [ScalarSevenLaw, line 64](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/ScalarSevenLaw.lean#L64) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/ScalarSevenLaw.lean#L64) | 218 |
| `Graviterra.Gaussian.Cycle.Twelve.real_separation` | [ScalarRealTwelve, line 67](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/ScalarRealTwelve.lean#L67) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/ScalarRealTwelve.lean#L67) | 186 |

## Source inventory

The union of local dependencies contains **250 modules** and 26,983 lines on Lean 4.28.0, counted once each. The [checksums](prediction.sha256) use repository-root paths. Some dependencies serve several papers. The index covers the selected statements, so additional examples and lemmas may be outside this list.
