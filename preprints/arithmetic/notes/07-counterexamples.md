# Boundary cases and failed inferences

## Empty response graph with three prime factors

The graph recovery in [the linear reduction](02-linear-reduction.md) uses two distinct primes. For a squarefree modulus with $k$ distinct prime factors, let $S_p$ be the positions at which $p$ divides a coefficient. A query at $i,j$ succeeds precisely when the two positions together meet every $S_p$. Equivalently the two sets of primes missed at the respective positions have empty intersection.

For three primes, if the three sets of positions are pairwise disjoint, no pair can succeed. Conversely, if two sets intersect, that position and any position from the third set give a successful pair. The sets are nonempty because $\lceil\log_2 p\rceil\le b$.

A first scan of all odd squarefree numbers through one million with at least three prime factors found at least one successful pair in all cases. That pattern is false in general.

| Distinct prime count | Moduli scanned | At least one successful pair |
|---:|---:|---:|
| 3 | 120,807 | 120,807 |
| 4 | 34,334 | 34,334 |
| 5 | 3,269 | 3,269 |
| 6 | 48 | 48 |

The search then targeted sparse, disjoint words. The following counterexamples have been checked with integer arithmetic. They are not claimed minimal.

### A 30-bit example

$976\,724\,869=127\cdot1879\cdot4093$.

| Prime | Positions with a positive valuation |
|---:|---|
| 127 | 7, 14, 20, 21, 27, 28 |
| 1879 | 11, 15, 17, 18, 19, 22, 25, 26, 29, 30 |
| 4093 | 12, 23, 24 |

All 465 unordered pairs including diagonal entries fail. The triple $(7,11,12)$ succeeds.

### A 67-bit example

$147\,572\,545\,148\,221\,521\,919=(2^{17}-1)(2^{19}-1)(2^{31}-1)$.

| Prime | Positions with a positive valuation |
|---:|---|
| 131071 | 17, 34, 50, 51, 67 |
| 524287 | 19, 38, 56, 57 |
| 2147483647 | 31, 62 |

All 2,278 unordered pairs including diagonal entries fail. To verify, test primality of the three listed factors, multiply them, and for every index sum the parities of $\lfloor 2^j/p^h\rfloor$ over positive $h$ until the quotient vanishes. This uses small integers.

These examples rule out a blanket assumption that a successful pair always exists. They do not disprove an algorithm that uses the input number itself in addition to its query responses. They do not create an obstacle to *deciding* an all-negative family once the factorization is known.

## Other pitfalls

* On $N=55$, a successful pair can join a position occurring in neither word to a common position. See the correction in the [linear reduction](02-linear-reduction.md).
* On $N=1003$, an interval hit exposes a factor but does not imply the product is nonzero modulo $N$. The [interval test](03-interval-test.md) handles this distinction.
* On $N=9$, $C_2=6$ does not vanish modulo 9, while $C_2^2$ does. The reduction from prime supports to ordinary unpowered products needs the actual local valuations when the modulus is not squarefree.
* The collision-free density argument for many exponents of the trace cannot supply an exponent for an arbitrary modulus. The two safe-prime calculation used smooth $p+1$ components.
* Formally cancelling a singular quotient over the rationals before reducing coefficients changes the order of vanishing. The [origins note](05-origins.md) identifies the resulting error.
