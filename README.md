# A sharp bound for projected ranks in a linear pencil

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/exchange/article.pdf) · [Statement](Challenge.lean) · [Proof](TetraStereo/Proof.lean) · [Verification](verification/README.md) · [Metadata](formalization.yaml)

Let A and J map a vector space X to Y, and let B map X to Z over the same field. At a scalar a observe only the B-image of the kernel of A − aJ. Suppose this projected rank agrees with its reference value along an infinite injective sequence. Under explicit monotonicity, closure and rank-nullity hypotheses, the sum of the absolute deviations over any finite set of parameters is at most the rank of the image of J. The estimate is attained when A equals J, B and J have the same kernel, the reference differs from one and the sample contains one.

## Scope of the comparison

[Scalar exchange in the seven-reading Gaussian geometry](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/exchange/article.pdf) · Section 4, Projected specialization, algebraic estimate and equality case

* `Graviterra.Exchange.projected_specialization`

The comparison proves the linear algebra estimate under the displayed hypotheses. In the Gaussian application X is the constrained domain, J is the input projection, B is the readout and the field contains the shear. The arithmetic field action, the calibration sequence and the involution exchanging the shear with a scalar require additional arguments.

## Provenance

Adapts the rank accounting in ScalarPencil to constant projected ranks. The equality clause makes the sharpness example explicit. See the [earlier proof source](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/ScalarPencil.lean) in Stereolib and the [series](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/README.md) for context. This project contains the Lean 4.37.1 development used for comparison.

The human researcher directed the work. ChatGPT Astra and Codex agents contributed to the mathematics, manuscript and Lean development. The structured author and maintainer fields identify the human contributor. The automation section gives the AI disclosure.

## Verification status

Local Comparator accepted the statements and proofs, checked the permitted axioms and reported success for Lean, NanoDa and con-ron. Challenge.lean contains deliberate statement holes. Solution.lean imports the complete proof module. See the [report](verification/report.json) and [checksums](SHA256SUMS). Registry review and human peer review are separate steps.
