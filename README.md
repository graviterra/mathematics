# Sharp interpolation of a convex gain curve from integer readings

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/prediction/article.pdf) · [Statement](Challenge.lean) · [Proof](TetraStereo/Proof.lean) · [Verification](verification/README.md) · [Metadata](formalization.yaml)

Consider a convex, nondecreasing, 1-Lipschitz real function that vanishes through one and takes the values max(5n/6 − 2, 0) at positive integers n. The possible parameters a for which its zeros are precisely the x satisfying ax ≤ 1 form the interval [5/12, 1/2]. We determine every feasible value at each real argument. The widest gap between the envelopes is 1/5, attained only at 12/5. An explicit family of sums of two positive parts attains every point of this band. For this family the reading at 12/5 recovers a.

## Scope of the comparison

[Prediction and fractional degree in Gaussian rank geometry](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/prediction/article.pdf) · Sections 10–11, the sharp band and the analytic consequences of the two-share formula

* `Graviterra.Prediction.sharp_band`

The comparison concerns real convex functions. The operator realization of these functions, their prediction interpretation and the Gaussian conjugacies lie outside this statement. The formula recovering a from one sample is asserted for the explicit family.

## Provenance

Combines and extends the scalar curve bounds from the ScalarReal development into one analytic statement. See the [earlier proof source](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/ScalarRealWidth.lean) in Stereolib and the [series](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/README.md) for context. This project contains the Lean 4.37.1 development used for comparison.

The human researcher directed the work. ChatGPT Astra and Codex agents contributed to the mathematics, manuscript and Lean development. The structured author and maintainer fields identify the human contributor. The automation section gives the AI disclosure.

## Verification status

Local Comparator accepted the statements and proofs, checked the permitted axioms and reported success for Lean, NanoDa and con-ron. Challenge.lean contains deliberate statement holes. Solution.lean imports the complete proof module. See the [report](verification/report.json) and [checksums](SHA256SUMS). Registry review and human peer review are separate steps.
