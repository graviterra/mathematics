# One shift for all observations

**A Lean proof of the unrestricted Fourier upper bound for binary rings**

[**Download the 314-module proof**](reproduction.zip) · [Upper bound](../lean/TetraStereo/Combinatorics/FourLawFUpper.lean#L15) · [Parity counts](../lean/TetraStereo/Combinatorics/FourLawFUpper.lean#L36) · [Linear growth](../lean/TetraStereo/Combinatorics/FourLawFScale.lean#L30) · [Reconstruction lemma](../lean/TetraStereo/Combinatorics/FourLawFAbelian.lean) · [Verification](REPLAY.md)

## What controls the order of a measurement?

On an eleven-site ring there are two arrangements that agree on every four-site reading. A six-site reading distinguishes them. Yet a ring of length seven needs only four sites in the worst case. Both lengths are prime. Counting prime divisors cannot predict the exact answer at a given length.

It does answer a different question **exactly**. Which families of lengths admit one fixed bound on measurement order? The [family theorem](../lean/TetraStereo/Combinatorics/FourLawFUpper.lean#L25) says precisely those with bounded numbers of distinct prime divisors. Prime powers may grow arbitrarily large and still have a uniform bound. Products of successively more distinct primes force the order to grow.

Write ω(n) for the number of distinct prime divisors and W(n) for the least sufficient order. Lean proves the following estimates.

| Scope | Bound |
| --- | --- |
| Every n ≥ 1 | ω(n) ≤ W(n) + 2 and W(n) ≤ 18(ω(n) + 3) |
| Every n > 1 | ω(n)/2 ≤ W(n) ≤ 72ω(n) |

The model identifies binary words under a change of origin, multiplication of indices by any invertible residue and a global exchange of the two colors. For a chosen list of offsets, count the starts and steps for which an odd number of sampled entries are marked. All starts and steps, including zero, are pooled. Offsets may repeat. The theorem uses the **entire indexed family** of counts at the specified even order. The order measures entries per reading. It does not bound the number of readings or the time needed for reconstruction.

## How the proof handles missing frequencies

The earlier [composition theorem](../lean/TetraStereo/Combinatorics/FourLawComposition.lean) assumed two different reconstruction statements. Both now have Lean proofs. The underlying question is how to force a single shift when each surviving Fourier coefficient imposes its own condition on the shift.

Let G be a finite abelian group. Suppose that for every prime p, at most pᵈ elements of G are killed by multiplication by p, with d ≥ 1. For rational arrays x and y with the same channel index set, compare all sums over a in G of products of entries x(a + tⱼ, iⱼ), and the analogous sums for y. Offsets and channels are chosen independently. If all these sums agree through order **3(d + 1)**, then y is a translate of x, with **one translation for all channels**. The channel index set may be infinite.

1. **Translate the data to phase equations.** For a character s and a channel where the Fourier coefficient of x is nonzero, form the ratio c of the coefficient of y to that of x. The desired equation is s(a) = c. Two-point data and conjugate frequencies handle zero coefficients. [Products and Fourier inversion](../lean/TetraStereo/Combinatorics/FourLawFDeck.lean) · [Common phase](../lean/TetraStereo/Combinatorics/FourLawFAbelian.lean)
2. **Represent a single equation at degree three.** Rationality preserves nonvanishing under multiplication of a frequency by units modulo |G|. Every even multiple of s is a sum of two such frequencies, by the Chinese remainder theorem. An odd multiple costs one more. Comparing an even multiple, two copies of s and the opposite of the next even multiple costs at most six. These comparisons force the ratios of the compressed multiples to be the correct powers of c. A geometric sum then gives a degree-three test which is |G| on the required equation and zero elsewhere. [Conjugation](../lean/TetraStereo/Combinatorics/FourLawFRational.lean) · [Two units](../lean/TetraStereo/Combinatorics/FourLawFUnits.lean) · [Powers](../lean/TetraStereo/Combinatorics/FourLawFWave.lean) · [Projector](../lean/TetraStereo/Combinatorics/FourLawFProject.lean#L49)
3. **Force a shared solution on small sets.** Multiply at most d + 1 such tests. On the reference array the identity shift satisfies all the equations. Equality of the two sums, and nonnegativity of the tests, force a successful shift on the other array. [Simultaneous solution](../lean/TetraStereo/Combinatorics/FourLawFProject.lean#L70)
4. **Pass from small sets to all equations.** The character-fiber [Helly theorem](../lean/TetraStereo/Combinatorics/FourLawFHelly.lean#L18) below forces a common shift. If infinitely many equations failed to have a common solution, one failed equation for each possible shift would already suffice for a finite contradiction. Fourier inversion recovers every channel.

### Why a conflict must be small

Take a minimal inconsistent list and set one equation aside. Translate the origin to a solution of the remaining r equations. They now read sᵢ(a) = 1. Write the equation set aside as t(a) = t(w). For each i there is a change uᵢ that satisfies t and all equations except the ith one.

Let H be the common kernel of the r characters. The relevant obstruction is the class of w in G modulo H + ker(t). Its order exceeds one because otherwise t(w) could be realized inside H. Pick a prime p dividing that order. For each i, the difference uᵢ − w belongs to ker(t). Multiplying uᵢ by the order of sᵢ(uᵢ) puts it in H. Consequently **the same prime p divides every one of those orders**. [Quotient argument](../lean/TetraStereo/Combinatorics/FourLawFConflict.lean#L19)

Scale each change until its own character value has order p. All other character values remain one. The pʳ combinations of these changes with coefficients from 0 through p − 1 give disjoint cosets of H, all taken into H by multiplication by p. Each fiber of that multiplication has at most pᵈ elements. Thus pʳ |H| ≤ pᵈ |H|, so r ≤ d. Including the equation set aside, a conflict needs at most d + 1 equations. [Fiber counting](../lean/TetraStereo/Combinatorics/FourLawFPacking.lean) · [Independent changes](../lean/TetraStereo/Combinatorics/FourLawFIndependent.lean)

## Applying the lemma twice

* With a registered step and named colors, the cyclic group has d = 1. [Six sites suffice](../lean/TetraStereo/Combinatorics/FourLawFInner.lean#L38) to recover the word up to translation.
* Use all those inner correlations as channels over the invertible step and the color bit. For the resulting group, [d = ω(n) + 2 suffices](../lean/TetraStereo/Combinatorics/FourLawFCRT.lean#L68). Odd prime powers each cost one. At the power of two, a cyclic subgroup of index at most two suffices. The color bit costs one. The [outer reconstruction](../lean/TetraStereo/Combinatorics/FourLawFOuter.lean#L40) selects a single step and color for all channels.
* Each outer factor costs at most six sites. Multiplication yields 6 × 3(ω(n) + 3) = 18(ω(n) + 3). The earlier [signed-cycle lower bound](../lean/TetraStereo/Combinatorics/FourLawRank.lean) gives the converse for bounded families.

The [complex-array radius theorem](../lean/TetraStereo/Combinatorics/FourLawFRadius.lean#L79) is a separate sufficient condition. It requires every frequency to be a sum of at most d supported frequencies and gives order 2d + 1. The rational theorem above does not require that condition.

## Scope and provenance

This supplement completes the bound in Sections 6–7 of the [original manuscript](https://github.com/graviterra/mathematics/blob/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/ring-order-law.pdf). The manuscript used primary components to assemble phases. The formal proof uses the Helly argument above. The historical manuscript and its original archive remain unchanged. The sharper special cases in Section 9, including W(p) ≤ 18 for odd primes, are outside this formalization. This proof establishes neither optimal constants nor a physical measurement protocol.

The manuscript situates this question in finite abelian reconstruction, including L. Pebody's work and the group-action methods of A. J. Radcliffe and A. D. Scott. The formal result concerns the specified scanner. Historical priority for the argument and independent mathematical review remain open.
