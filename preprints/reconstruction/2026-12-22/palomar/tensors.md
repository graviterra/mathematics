# Sharp reconstruction from tensor powers and projector moments

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Collection](../README.md) · [Manuscript](../tensors/article.pdf) · [Registration overview](README.md) · [Source checksums](tensors.sha256)

## Verified Lean 4.37.1 project

[65bde71894fac248a973b0425136eba18bdd3d41](https://github.com/graviterra/mathematics/tree/65bde71894fac248a973b0425136eba18bdd3d41)

[Statement](https://github.com/graviterra/mathematics/blob/65bde71894fac248a973b0425136eba18bdd3d41/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/65bde71894fac248a973b0425136eba18bdd3d41/TetraStereo/Proof.lean) · [Metadata](https://github.com/graviterra/mathematics/blob/65bde71894fac248a973b0425136eba18bdd3d41/formalization.yaml) · [Comparison](https://github.com/graviterra/mathematics/blob/65bde71894fac248a973b0425136eba18bdd3d41/verification/report.json) · [Source archive](https://github.com/graviterra/mathematics/archive/65bde71894fac248a973b0425136eba18bdd3d41.zip)

**Section 2, finite-family case of Theorem 1 and classification by maximal members**

Let S be a finite nonempty family of subspaces over any field. For any degree at least the number of inclusion-maximal members of S, the tensor power of C lies in the sum of the tensor powers of the members of S exactly when a member contains C. Two nonempty finite families have identical sums at all positive degrees exactly when their maximal members coincide. The ambient vector space can have arbitrary dimension.

* `Graviterra.TensorDetection.finite_recovery`
* `Graviterra.TensorDetection.finite_classification`

The proof constructs tensor powers as free modules on tuples modulo the multilinearity relations. The empty family and the singleton family consisting of the zero subspace have the same positive-degree record. The sharpness constructions, bounds against unrestricted competitors and projector moment results are outside this comparison.

Local Comparator accepted the independent statement comparison, axiom check and all three kernel checks. This record contains no Palomar registration.

## Earlier Lean 4.28.0 research targets

Separate the field-independent subspace order theorem from the real projector statement. State support bounds, finite index hypotheses and the convention distinguishing an empty family from a singleton zero subspace.

The following list records the earlier research plan. Its declarations can differ in formulation and scope from the checked statements above.

| Existing declaration | Exact source | Local dependency count including target |
|---|---|---:|
| `Graviterra.TensorDetection.finite_classification` | [TensorDetection, line 80](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/TensorDetection.lean#L80) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/TensorDetection.lean#L80) | 5 |
| `Graviterra.TensorDetection.two_families` | [TensorDetectionTwoFamilies, line 57](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/TensorDetectionTwoFamilies.lean#L57) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/TensorDetectionTwoFamilies.lean#L57) | 7 |
| `Graviterra.TensorDetection.Law.Projection.operator_recovery` | [TensorDetectionOperator, line 84](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/TensorDetectionOperator.lean#L84) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/TensorDetectionOperator.lean#L84) | 10 |
| `Graviterra.TensorDetection.Law.Projection.prescribed` | [TensorDetectionLawSharp, line 21](../research/gaussian-intrinsic/formal/TetraStereo/Gaussian/TensorDetectionLawSharp.lean#L21) · [Stereolib](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/TensorDetectionLawSharp.lean#L21) | 11 |

## Source inventory

The union of local dependencies contains **20 modules** and 1,644 lines on Lean 4.28.0, counted once each. The [checksums](tensors.sha256) use repository-root paths. Some dependencies serve several papers. The index covers the selected statements, so additional examples and lemmas may be outside this list.
