# One set of integer points for many moduli

**In dimension five, a single configuration with *L*(5) integer points attains the weak maximum at every modulus whose prime factors are sufficiently large.** The modulus may be a prime, a prime power or a product of different primes. Lean also proves a numerical comparison between any two such moduli under an explicit condition.

[Main theorem](lean/TetraStereo/Combinatorics/ShortLinkRough.lean#L40) · [Numerical comparison](lean/TetraStereo/Combinatorics/ShortLinkFive.lean#L55) · [Six-point example](#six-points-that-pass-at-71-and-fail-at-every-larger-length) · [Replay](REPLAY.md) · [Full source and logs](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/moduli-2026-12-15/reproduction.zip)

Let *n* > 1. The weak maximum *w*(*n*, *d*) is the largest number of points in (ℤ/*n*ℤ)<sup>*d*</sup> for which every zero sum of length *n* is constant. Points may be repeated in the sum. Write *L*(*d*) for the maximum number of vertices of a hollow rational polytope in dimension at most *d*, with the lattice intrinsic to each face. We use the equivalent integer configuration formulation in the proofs.

## Two different thresholds

| Hypothesis on *n* | Conclusion |
|---|---|
| Every prime factor exceeds a sufficiently large bound depending on *d* | Through dimension five, one integer maximizer in each dimension works for all such *n*. The proof gives [existence of the bound](lean/TetraStereo/Combinatorics/ShortLinkRough.lean#L37). |
| Every prime factor exceeds 2<sup>1,048,576</sup> | [Equality through dimension four](lean/TetraStereo/Combinatorics/ShortLinkThrough.lean#L25). In dimension five, [the gap is at most five](lean/TetraStereo/Combinatorics/ShortLinkFive.lean#L61). |
| At least one prime factor exceeds 2<sup>1,048,576</sup> | [The upper bound](lean/TetraStereo/Combinatorics/ShortLinkRough.lean#L47) *w*(*n*, 5) ≤ *L*(5) + 5 still holds. |

Small factors matter even at arbitrarily large moduli. At [every positive even length](lean/TetraStereo/Combinatorics/ShortLinkEven.lean#L27), the weak maximum is exactly 2<sup>*d*</sup>. In dimension five this gives 32. At [every odd length greater than one](lean/TetraStereo/Combinatorics/ShortLinkEven.lean#L41) the maximum is at least 42.

The result concerns the **weak** zero-sum problem. The exact value of *L*(5) and a numerical cutoff guaranteeing equality in dimension five remain open.

## Where two answers can still differ

Take the lattice maximum and all five-dimensional weak maxima with every prime factor above the numerical cutoff. **Any two answers in this collection differ by at most five**, even if both come from composite moduli. This [pairwise conclusion](lean/TetraStereo/Combinatorics/ShortLinkFive.lean#L55) is stronger than comparing each answer separately with the lattice maximum.

Suppose one answer reaches size *m* while another falls short. Put *b* = max(42, 2*L*(4)). Then [all three restrictions](lean/TetraStereo/Combinatorics/ShortLinkCommon.lean#L25) must hold.

- *b* < *m* ≤ *b* + 5
- *m* ≤ 53
- 3*m* ≤ 62 + 4*L*(4)

| *L*(4) | Sizes where the two existence tests could disagree |
|---|---|
| 20 or 21 | 43–47 |
| 22 | 45–49 |
| 23 | 47–51 |
| 24 | 49–52 |
| 25 | 51–53 |
| 26 | 53 |
| 27 or more | None |

The table lists comparison sizes. The maxima themselves can be larger. For example, if *L*(4) = 21, then **any one answer reaching 48 forces all the answers to agree** by [the upper-end criterion](lean/TetraStereo/Combinatorics/ShortLinkFive.lean#L67). Across all unknown values of *L*(4), the union of the rows is still 43–53.

### How many exact tests?

The [search theorem](lean/TetraStereo/Combinatorics/ShortLinkQuery.lean#L23) is a binary search relative to exact yes-or-no answers. It gives three query bounds.

| Question | Adaptive bound |
|---|---|
| What is *L*(5)? | [Seven tests](lean/TetraStereo/Combinatorics/ShortLinkQuery.lean#L46) of whether the integer obstruction at a specified size vanishes, starting from 42–126. |
| At a prime above the cutoff, is *w*(*p*, 5) equal to *L*(5)? | [Four rounds](lean/TetraStereo/Combinatorics/ShortLinkQuery.lean#L74), each with at most one lattice test and one prime-field test. |
| Same comparison with *b* supplied | [Three rounds](lean/TetraStereo/Combinatorics/ShortLinkQuery.lean#L82), again with at most two tests per round. The four-dimensional weak maximum at the same prime supplies *L*(4). |

For the comparison, the searches stop at a ceiling above which the answers must agree. A single test can require a whole [catalogue of ideal calculations](https://github.com/graviterra/mathematics/tree/main/preprints/zakharov/ideal-tests-2026-12-15/). The Lean definitions are noncomputable. These query bounds give neither a runtime bound nor evaluated obstruction integers.

## Why composites work

**A witness descends to every divisor.** Lift a configuration modulo *n* to integer points. A failed sum at length *p* dividing *n* can be repeated *n*/*p* times. The average stays fixed and the list stays nonconstant. Therefore [every prime divisor bounds the maximum from above](lean/TetraStereo/Combinatorics/ShortLinkDivisor.lean#L46).

**A fixed integer configuration has finitely many kinds of failure.** A failed sum has an integral mean in a [finite box](lean/TetraStereo/Combinatorics/ShortLinkMean.lean#L24). At a given mean, two failed lists concatenate. Their lengths add. The [least positive gap between attainable positive lengths](lean/TetraStereo/Combinatorics/ShortLinkPeriod.lean#L41) divides them all. Two consecutive multiples of that gap generate all sufficiently large multiples.

Consequently, for every fixed integer configuration there is a [finite set of positive divisors](lean/TetraStereo/Combinatorics/ShortLinkLaw.lean#L17) such that, beyond a threshold, reduction fails exactly at lengths divisible by a member of the set. The configuration satisfies the intrinsic lattice condition exactly when such a list can be chosen [without the divisor one](lean/TetraStereo/Combinatorics/ShortLinkLaw.lean#L49). This statement concerns fixed coordinates. The maximizing coordinates are allowed to depend on the modulus.

Together these arguments make [prime stabilization equivalent to simultaneous realization by one integer maximizer](lean/TetraStereo/Combinatorics/ShortLinkRough.lean#L19) in every dimension. The [dimension-five prime theorem](https://github.com/graviterra/mathematics/tree/main/preprints/zakharov/2026-12-15/) supplies the hypothesis in dimension five.

**The numerical comparison needs more.** A [coordinate bound](lean/TetraStereo/Combinatorics/ShortLinkHeight.lean#L51) controls reduction whenever every prime factor exceeds the corresponding determinant bound. Lift the coefficients of an affine reading modulo one prime to integers and subtract. The residual row is divisible by the prime, and [the quotient is still rational affine](lean/TetraStereo/Combinatorics/ShortLinkDigit.lean#L14). Repeat for the remaining factors, including repetitions.

Outside the comparison interval and above *b*, a witness at one eligible prime gives a [common integer model](lean/TetraStereo/Combinatorics/ShortLinkCommon.lean#L57). In the exceptional 48-point chart, the [twelve-line argument](https://github.com/graviterra/mathematics/tree/3cfeb2e1842e0dd341e35763dad573bf2d87f8f5/preprints/zakharov/kernel-2026-12-15/) produces bounded equations. Their rational kernel admits [small integer generators](lean/TetraStereo/Combinatorics/ShortLinkBasis.lean#L121). Keeping the constant function and at most five generators gives a [model of coordinate height at most 2<sup>130,000</sup>](lean/TetraStereo/Combinatorics/ShortLinkRebuild.lean#L14). The model works simultaneously at every eligible modulus.

## Six points that pass at 71 and fail at every larger length

Take these [six integer points](lean/TetraStereo/Combinatorics/ShortLinkSix.lean#L14), each with an odd number of nonzero entries. Their fifth coordinate is fixed at one.

```text
( 0, −1, −1,  0, 1)     (−1, −1, −1, −1, 1)
( 0,  0,  1, −1, 1)     (−1, −1,  1,  1, 1)
( 1,  0,  0,  1, 1)     (−1,  1, −1, −1, 1)
```

At odd length, every failed sum must be an [exact integer zero in the first four coordinates](lean/TetraStereo/Combinatorics/ShortLinkExtreme.lean#L22). Its possible lengths are [exactly 9*x* + 10*y*](lean/TetraStereo/Combinatorics/ShortLinkSix.lean#L63) for nonnegative integers *x*, *y*. The multiplicities in column order are (*x*, 2*x* + 2*y*, 3*x* + 4*y*, *y*, *x* + *y*, 2*x* + 2*y*). Every positive even length fails using two distinct labels. At length two those labels coincide after reduction. The test keeps all six labels.

Thus at every positive length *n*, the [test passes exactly when](lean/TetraStereo/Combinatorics/ShortLinkClass.lean#L32) *n* is odd and the remainder after division by nine exceeds the quotient. The [last success is 71](lean/TetraStereo/Combinatorics/ShortLinkClass.lean#L41). The full configuration fails the intrinsic condition, yet [every proper subset satisfies it](lean/TetraStereo/Combinatorics/ShortLinkDelete.lean#L75).

This is a statement about six specified points. It establishes neither a universal threshold of 71 nor an upper bound of 42 on the whole ternary model.
