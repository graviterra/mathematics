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
| Ten from the nonzero primitive pair coefficient alone | `PrimeRing.residue_cover`, `PrimeRing.ten_primitive` |
| Cyclic binary list with even length and nonzero first and second Fourier coefficients | `Law.Spectral.Binary.Cyclic.two_fourier_orders` |
| Six for a symmetric reference word | `Midpoint.Free.deck`, `Law.Spectral.Binary.Cyclic.coset_deck`, `PrimeRing.six_symmetric` |
| Ten when the half-order is an odd prime power or odd product of two primes | `ten` in `FourLawSZPhase.lean` |
| Sufficient criteria for six | `automatic_six`, `cubic_six`, `residual_six`, `quotient_six` with the respective hypotheses in their declarations |

All names above are under `TetraStereo.Four`. The main Fourier namespace is `Law.Spectral.Split.Fourfold`. The lower construction uses `Law.Spectral.Anchor.Resolve.Seven.Decagon`.

## Ten offsets

The entry point is `FourLawRingProof.lean`. For an odd prime and a word `v`, the only measurement hypothesis in `PrimeRing.ten_primitive` is `pairFourier (ones v) 2 ≠ 0`. The theorem compares the full moving counts at ten offsets with any binary word `w`. The proof discharges the earlier `ResidueCover` hypothesis internally. The formal coefficient uses the conjugate character compared with the manuscript, so the nonvanishing tests agree. The corollary `PrimeRing.ten_moments` gives a sufficient test using only two sums modulo p.

When twelve divides the step-group order and the fourth-order channels miss residue six, `Rings.band` restricts the pair support. `Rings.equilateral` forces a live odd multiple of three. The argument uses signed channels and additive Fourier inversion. `Rings.choose_word` chooses a centred minority. `Rings.pair_gap` and `Rings.triple_gap` transfer the forbidden coefficients to field moments. The absence of the other odd class now contradicts `Series.rigid`. Its proof uses three coefficients of a polynomial in one variable, followed by `Series.binary` on twelve-cycles.

## Six offsets

In `FourLawCycSix.lean`, `Binary.Cyclic.Symmetric` records a nonempty, centred strict minority in a view of the reference word at an odd prime. Its symmetry generator has order h at least two, with h⁴ at least p−1. The quotient size n = (p−1)/h must be even. The Fourier coefficients of the binary coset list at 1 and 2 must both be nonzero. A generator of the field units and a primitive n-th root specify the coordinates. The rival needs no symmetry or Fourier hypothesis.

`Midpoint.Free.deck` transfers symmetry and recovers centred triple counts by polynomial interpolation. `Binary.Cyclic.coset_deck` divides out the common multiplicity. `Binary.Cyclic.two_fourier_orders` then recovers a shift of the list. The scanner statement `PrimeRing.six_symmetric` uses nonzero steps and permits repeated offsets. For a concrete case, `Binary.Cyclic.At73.spectrum` verifies both occupied and missing orders and `Binary.Cyclic.At73.recovered` proves the parity theorem against every rival for the 18 marks in the manuscript. The general six-offset conjecture remains open.

## How the tests differ

In `FourLawRingProof.lean`, `PrimeRing.pair_zero_of_symmetry` proves that a dilation of order h preserving any affine or colour-exchanged view forces the original pair coefficient at every frequency m with h ∤ m to vanish. Hence h > 2 rules out the primitive pair test. `PrimeRing.six_without_primitive` combines vanishing at frequency 2 for the length-73 word with recovery from the nonzero-step six-offset table against every rival. A pair of repeated offsets cancels in a parity reading, so the same word is recoverable from the ten-offset table as well.
