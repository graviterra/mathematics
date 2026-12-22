# Twelve offsets determine a binary ring of prime length

**Michael J Reale, Ph.D. and ChatGPT Astra**

Graviterra · 21 December 2026 · Research draft

[**Read the manuscript**](prime-rings.pdf) · [LaTeX](source/prime-rings.tex) · [Proof entry point](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawRingProof.lean) · [Download the proof](reproduction.zip) · [Replay](REPLAY.md)

**Every prime length admits order twelve. Four fails at infinitely many primes.** Thus the largest necessary even order over prime lengths lies between 6 and 12. Whether six always suffice is open.

Choose a list of offsets starting at zero. For every starting point and nonzero step, visit the indicated sites and count that frame if an odd number of visits land on marks. Each table entry is one integer. The theorem uses the full table of lists of a given length, with repetitions allowed. It identifies words up to translation, nonzero rescaling and a global exchange of colours.

## What changes the bound

The proof chooses a single change of step that matches the pair counts. It also matches the triple coefficients at sums of two odd frequencies that occur in the data. If two centred words disagree even after reflection, their first midpoint discrepancies force a difference at exactly such a sum. [Registration](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawSZRegister.lean) · [Midpoint argument](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawSZShiftTriples.lean)

The lower bound works at every prime congruent to 1 modulo 5. At length 11 take the marks `{0,1,2,6,10}` and `{0,1,2,3,6}`. Their four-offset tables agree. The list `(0,1,2,3,5,6)` gives **68 and 52** out of 110 frames. [Five-mark theorem](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawYPrime.lean) · [Exact Lean calculation](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawPrimeEvidence.lean)

## Other ways to recover the word

| Data or hypothesis | Conclusion | Verification |
|---|---|---|
| Fixed strict minority size $k$, even order $r$ | It suffices to count the affine maps taking each $\min(k,r)$-set into the marks | [Lean](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawTop.lean) |
| Three families of products of pair and triple channels, fixed nonempty minority size | Equivalent to order twelve at odd primes | [Lean](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawPanels.lean) |
| One two-site calibration and distinct sets of sizes ten and twelve | Reconstruction at every prime above 20, with shorter levels for smaller primes | [Lean](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawPublication.lean) |
| Primitive pair coefficient and its double when the half-order is even | Eight offsets suffice | [Lean](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawExtension.lean) |
| Primitive pair coefficient with the stated fourth-order or mixed triple support test | Ten offsets suffice | [Lean](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawPrimitiveTen.lean) |
| Nonzero primitive pair coefficient alone, odd prime | Ten offsets suffice | [Lean theorem](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawRingProof.lean) · [Proof](source/mixed.tex) |
| Nonempty centred minority with multiplicative symmetry of order $h\ge 2$, $h^4\ge p-1$, even quotient size and nonzero quotient coefficients 1 and 2 | Six offsets suffice | [Lean theorem](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawRingSix.lean) · [Hypotheses](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawCycSix.lean) · [Proof](source/cyclic.tex) |
| Two nonzero field moments and a coverage condition on pair frequencies | Six offsets suffice | [Lean](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawSZAutomatic.lean) |

The primitive coefficient is the Fourier coefficient at frequency 2 on the full multiplicative group. Its character generates the dual of steps modulo sign. It can vanish. The proof of universal twelve uses no support test on the input.

There is a short arithmetic test for ten offsets. For $k$ marks at positions $a$, compute $k\sum a^2-(\sum a)^2$ modulo $p$. A nonzero result suffices. [The proof](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawRingProof.lean) works directly in the original coordinates.

The [73-site example](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawCycExample.lean) shows the six-offset test in action. Its 18 marks occupy six consecutive cosets of the subgroup $\{1,8,64\}$. The cyclic list has active Fourier orders 24 and 12 even though orders 6 and 3 vanish.

**Why can the six-offset test succeed when the ten-offset test fails?** A symmetry of order $h$ forces all pair frequencies outside the multiples of $h$ to vanish. Here $h=3$, so frequency 2 vanishes on the full group. The two coefficients required on the quotient both survive. [Lean proves both vanishing and recovery](../2026-12-16/lean/TetraStereo/Combinatorics/FourLawRingProof.lean#L84). Ten offsets still recover this word by appending two equal pairs to any six-offset list.

[Verification scope](COVERAGE.md) · [Adversarial review](REVIEW.md) · [Earlier ring results](../2026-12-16/) · [Stereolib sources](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/FourLawRingProof.lean)
