# How many sites determine a binary ring?

[**Twelve offsets suffice at every prime**](../2026-12-21/) · [Manuscript](../2026-12-21/prime-rings.pdf) · [612-module proof](../2026-12-21/reproduction.zip) · [Lean statements](lean/TetraStereo/Combinatorics/FourLawPublication.lean)

[**When decay turns into growth**](direction/) · [490-module archive](direction/reproduction.zip) · [Lean proof](lean/TetraStereo/Combinatorics/FourLawXResults.lean) · [29-site calculation](direction/TURN.md)

**The universal six-site question for prime rings** asks whether the full table of six-offset parity counts determines every binary ring of prime length up to the allowed changes of coordinates and colors. [Eleven sites](four-site-recovery/ELEVEN.md) force the bound to be at least six. The [general prime bound](../2026-12-21/) is 12. The direction study gives six for rings with enough symmetry about a center and for a family built from multiplicative cosets. The unrestricted question remains open.

[**When a six-site measurement forces a ring**](return/) · [471-module archive](return/reproduction.zip) · [Lean classification](lean/TetraStereo/Combinatorics/FourLawWResults.lean) · [Exact examples](return/EXAMPLES.md)

The [rooted test](rooted/) tries to identify one marked presentation. The [executable decoder](decoder/) uses the six-offset parity table to find one whenever either color supports a positive quadratic certificate. The [return theorem](return/) gives an independent characterization of decoder success from the source word. Failure requires exact signed reproductions of every rooted presentation in both colors. A failure of this decoder would leave uniqueness undecided.

[**Six sites at safe primes**](selector/) · [392-module archive](selector/reproduction.zip) · [Phase test](lean/TetraStereo/Combinatorics/FourLawQOrbitTest.lean#L55)

[Prime bounds and eight-site test](prime/) · [350-module archive](prime/reproduction.zip) · [Unrestricted Fourier proof](fourier/) · [314-module archive](fourier/reproduction.zip) · [Original study package](reproduction.zip) · [Manuscript](ring-order-law.pdf) · [LaTeX](ring-order-law.tex) · [Lean entry point](lean/TetraStereo/Combinatorics/FourLawResults.lean) · [Census](census.txt) · [Verification](REPLAY.md)

The ring has a binary word of length n > 0. We identify words under translation, multiplication by any invertible residue and an optional global exchange of colors. The scanner reports an odd-parity count over all starts and all steps for each list of offsets. At even positive order k these readings are equivalent to all invariant polynomials of degree at most k. The same number of sites may allow many readings. This model differs from ordinary rotation or dihedral equivalence.

[![Two eleven-site rings agree at order four, then give counts of 52 and 68 at order six.](eleven.svg)](four-site-recovery/ELEVEN.md)

## Three questions about one instrument

| What are we trying to recover? | Result | Evidence |
| --- | --- | --- |
| Which block length was present before damage? | Four-site readings preserve the full identification guarantee under the stated promises. | [Recovery theorem](four-site-recovery/) · [ZIP](four-site-recovery/reproduction.zip) |
| Can one fixed order identify every observed ring? | No. A pair can first separate at any prescribed even order from four onward. | [Signed cycles](ring-measurement-hierarchy/) · [ZIP](ring-measurement-hierarchy/reproduction.zip) |
| How many sites suffice at one length? | The largest root multiplicity gives the exact answer. | [11-page paper](ring-order-law.pdf) · [Lean results](lean/TetraStereo/Combinatorics/FourLawResults.lean) · [Census](census.txt) |

## Exact law

For every allowed alignment g, let a(x,gy) count the agreeing sites. With multiplicities, form the polynomial

    Hxy(z) = sum_g z^a(x,gy)
    Fxy(z) = Hxx(z) + Hyy(z) - Hxy(z) - Hyx(z).

For two inequivalent words, the first separating order is the multiplicity of the root z = 1 in Fxy. For an equivalent pair set this number to zero. The maximum across all pairs is the least sufficient order W(n). It is always even. The exact characterization entails a finite search over words. No fast formula from n alone is claimed.

For a particular pair and k, replace each z^a by a^k using the convention 0^0 = 1. The resulting contrast is nonnegative and vanishes exactly when the entire order-k records agree. This avoids offset enumeration for a supplied pair. Computing the length maximum can still be exponential.

## Proof index

The Lean namespace is `TetraStereo.Four.Law`. Each row links to the defining file.

| Result | Proof |
| --- | --- |
| One integer comparison, all measurement degrees | [moment_law, contrast_nonneg](lean/TetraStereo/Combinatorics/FourLawMoment.lean) |
| Reduction to diagonal buckets for enumeration | [bucket](lean/TetraStereo/Combinatorics/FourLawDiagonal.lean) |
| Computable definition, correctness, evenness | [orderAt, exact_order, even_order](lean/TetraStereo/Combinatorics/FourLawCutoff.lean) |
| Pairwise threshold and length maximum by roots | [depth_law, max_contact](lean/TetraStereo/Combinatorics/FourLawPolynomial.lean) |
| Exact values 2, 4, 6 at the primes 3, 7, 11 | [three, seven, eleven, omega_fails](lean/TetraStereo/Combinatorics/FourLawPrimes.lean) |
| Repetition preserves comparisons, divisibility implies monotonicity | [repeat_iff, divides](lean/TetraStereo/Combinatorics/FourLawRepeat.lean) |
| Quadratic data determine all repeating block lengths | [same_block, primitive_cutoff](lean/TetraStereo/Combinatorics/FourLawPrimitive.lean) |
| r independent coprime factors of size at least five force order at least r for r ≥ 3 | [cycle_bound, primes_lower, omega_bound](lean/TetraStereo/Combinatorics/FourLawRank.lean) |
| Prime bounds and optimal cost of independent stages | [prime_bound, uniform_growth](lean/TetraStereo/Combinatorics/FourLawPGlobal.lean) · [cyclic_threshold](lean/TetraStereo/Combinatorics/FourLawPExact.lean) · [independent_iff, prime_scan](lean/TetraStereo/Combinatorics/FourLawPBudget.lean) |
| Eight-site certificate against every rival | [prime_eight](lean/TetraStereo/Combinatorics/FourLawPEight.lean) · [separation_31](lean/TetraStereo/Combinatorics/FourLawPResults.lean) |
| Unrestricted bound and bounded families | [fourier_upper, bounded_iff, parity_upper](lean/TetraStereo/Combinatorics/FourLawFUpper.lean) · [linear_growth](lean/TetraStereo/Combinatorics/FourLawFScale.lean) |
| Two-stage reduction | [outer_eq, compose_bounds](lean/TetraStereo/Combinatorics/FourLawComposition.lean) |
| Primitive divisor formula, actual parity counts, template test and bound at 6,126,120 | [primitive_law, exact_parity, templates, eight](lean/TetraStereo/Combinatorics/FourLawResults.lean) |

In Lean, `good n k` tests whether every pair tied at k is tied at 2n. The latter order separates all orbits by the minority theorem. The orders below 2n where the test fails form an initial segment. Its size is `orderAt n`. The polynomial maximum and the least sufficient order both equal this integer. The Python implementation accelerates this search by using representatives, even degrees and diagonal moment groups.

## How much do distinct prime divisors explain?

The exact answer varies among primes. Lean verifies the lower bound ω(n) ≤ W(n) + 2. An earlier signed-cycle construction, included here, gives a pair with first separating order eight at n = 6,126,120. Its existence proves W(n) ≥ 8 at that length.

The [new Lean supplement](fourier/) proves W(n) ≤ 18(ω(n) + 3) for every positive n and discharges both premises of `rank_bridge`. A family has bounded measurement order exactly when its numbers of distinct prime divisors are bounded. The original PDF predates this formalization. The [prime supplement](prime/) proves W(p) ≤ 18 for every prime, improves the bound for odd n > 1 to 12(ω(n)+1), and proves W(n) ≤ 45ω(n) for n > 1. It also gives a reference-word test that identifies a specific 31-site word at order eight. The [selector supplement](selector/) lowers that example to six, gives twelve for all primes congruent to 3 modulo 4 and proves an optimal uniform six for safe primes. The optimal worst-case prime constant remains open. The manuscript discusses the related work of Pebody, Radcliffe and Scott, signed-graph switching and group-averaged kernels. Historical priority and independent mathematical review remain open.

The computation through 21 and separate scanner check through 13 are finite program checks. No laboratory measurement, physical realizability, general chemical interpretation or statistical robustness is inferred. The source extraction and manuscript are local research materials.
