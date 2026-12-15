# An adaptive schedule versus consecutive powers

Finite comparison • 15 December 2026

We reused the 104 distinct products of [note 226](226-real-prefixes.md) and the three older stress products with $N\equiv3\bmod4$. Inputs in the first group are products of two distinct primes of equal widths 9, 11, …, 33 bits, one prime in each odd residue class modulo four. These are previously studied examples. The widths in the table are prime widths.

For $b=\operatorname{bitlength}(N)$ take the first $b$ splitting primes through $4b^2$, including two when $N\equiv7\bmod8$. There were enough on each input. Otherwise the experiment would report a shortage. Start one search at each of the first four odd members. Keep reduced powers whose leading coefficients are supported on this list. Reject at most $8b^2$ times, including discarded zero-exponent dependencies in the consecutive walk. All seed selection and form operations use $N$ alone.

The adaptive schedule follows [note 230](230-volume.md). The walk uses exponents one, two and onward. Every first dependence for the 416 consecutive searches on the 104 inputs gave zero exponent. To avoid an artificial handicap, each walk kept its independent columns, discarded such a dependence and continued until a useful one or exhaustion.

| On the 104 products | Adaptive | Consecutive |
|---|---:|---:|
| Seed queries | 416 | 416 |
| Rejected for outside support | 341,575 | 435,095 |
| Discarded dependencies | 0 | 22,466 |
| Retained including the useful final column | 11,917 | 14,707 |
| Generation squarings from doubling | 78,224 | 0 |
| Sum of bit lengths of returned order multiples | 80,758 | 7,794 |
| Proper divisors | 279 | 278 |
| Modular roots | 137 | 138 |
| Distinct inputs split | 100 | 100 |

Both recovered a factor on all 214 queries where the target was a nonsquare at some actual prime. This condition was evaluated only after the search. Of the 279 adaptive splits, 256 came from ambiguity and 23 from a failed denominator in scalar tracking. The four products left unresolved by both sets of four direct queries were 2805239, 2706766804387, 1332869889851 and 12609311411675347. [Reusing the first relation](233-reuse.md) handled all four.

Both methods also returned an answer at every seed of the 63- and 72-bit stress inputs. For the 111-bit input both exhausted the cap on all four seeds. There were only 1, 5, 6 and 10 retained adaptive columns. [A different walk](234-first-relation.md) recovers an order there. The adaptive rule guarantees the quality of a dependence once reached. The larger readout exponents and matrix costs prevent inferring a speedup from this table.

[All 856 rows](class-filter.csv) include failures. PARI quadratic form powering checked each nonzero order multiple and each representative used in those relations. Each returned root was squared modulo $N$. Every nontrivial gcd was checked against the construction primes, then used to compute the 31 projective masses of [note 196](196-interval-masses.md). The [replay specification](REPLAY.md) describes all digest conventions.
