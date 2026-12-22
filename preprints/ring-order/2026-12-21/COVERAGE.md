# Proof boundary

In the extracted project the source directory is `proof/TetraStereo/Combinatorics/`. In Mathematics the shared Lean tree is under `preprints/ring-order/2026-12-16/lean/`. In Stereolib the same files are under `TetraStereo/Combinatorics/`.

| Claim | Formal declaration or file |
|---|---|
| Affine equivalence with optional colour flip, twelve offsets, all primes | `PrimeRing.reconstruction` |
| Sharp example at eleven and lower bound on every prime congruent to one modulo five | `Law.eleven`, `PrimeEvidence.eleven_counts`, `PrimeRing.five_marks`, `Decagon.six_needed`, `Decagon.infinitely_many` |
| Universal interval from 6 to 12 | `prime_bounds` in `FourLawSZBounds.lean` |
| Fixed-layer equivalence between all-step parity counts and unit-step marked counts | `TopDegree.parity_iff_top` |
| Three families of step correlations | `Panels.iff_scans` on a nonempty strict minority layer |
| Distinct offsets with one calibration | `PrimeRing.distinct`, `Distinct.scanner`, `TopDegree.inject_up` |
| Eight and ten at explicit support tests | `primitive_eight`, `primitive_ten`, `primitive_mixed_ten`, `route_eight`, `route_ten` |
| Ten when the half-order is an odd prime power or odd product of two primes | `ten` in `FourLawSZPhase.lean` |
| Sufficient criteria for six | `automatic_six`, `cubic_six`, `residual_six`, `quotient_six` with the respective hypotheses in their declarations |

All names above are under `TetraStereo.Four`. The main Fourier namespace is `Law.Spectral.Split.Fourfold`. The lower construction uses `Law.Spectral.Anchor.Resolve.Seven.Decagon`.

## Written steps

The manuscript proves an additional ten-offset implication assuming only nonvanishing of the primitive pair coefficient. Lean proves the case split `PrimeRing.ten_of_cover` with the extra assumption `PrimeRing.ResidueCover`. In the remaining case, 12 divides the step-group order and the fourth-order channels miss residue 6 modulo 12. The needed implication forces two live odd triple frequencies, one divisible by three and one prime to three. The Fourier argument and the power-series derivation of the coefficient restrictions are written mathematics. The scalar elimination, determinant and binary polynomial checks in `FourLawPrimeEvidence.lean` are formal. In particular `quadratic` starts with three coefficient equations, and `coset_constant` starts with the Laurent expansion on a twelve-cycle.

The finite polynomial argument in `FourLawSixGrid.lean` checks a two-grid lemma. It does not derive the cyclic three-deck from scanner data or establish all of the cyclic phase argument.

The general six-offset conjecture remains open. Neither an explicit test on one word nor a finite example proves the test is exhaustive.
