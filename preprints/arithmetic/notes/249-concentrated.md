# Concentrating 406,901 positions in one discriminant

Finite experiment • 15 December 2026

The new 136-bit product of [note 246](246-fresh.md) had zero parity kernel after pooling three or four points on eleven tables. I tested a separate hypothesis. Staying in one field restricts which primes can occur in primitive values and may give more overlap per position. Here is the comparison, including failures of that hypothesis at lower point counts.

## A deterministic choice after the pooled failure

Let $N=51706316784584546778232446551989170729731$. For each of the eleven previously unsuccessful auxiliary primes $k$ score
$$
 S(k)=-\tfrac12\log k+\sum_{p\le199}
             \chi_{-kN}(p)\frac{p\log p}{p^2-1}.
$$
At odd primes use the Legendre symbol, including zero. At two use $+1$ for $kN\equiv7\bmod8$ and $-1$ for $kN\equiv3\bmod8$. Choose the highest score, preferring the smaller multiplier on a tie. The choice was $k=101$, seed $r=5$. The score is a search heuristic. At an unramified odd prime a primitive represented value divisible by that prime requires a split discriminant, by transforming the primitive vector to the first basis vector. This motivates rewarding split primes. The exact weights and the cutoff do not have an optimality proof.

Take $J$ of [note 237](237-failed-roots.md) for this seed. Replace the combined list of $11(2\cdot136^2-1)=406901$ positions by $J^h$ for **consecutive** indices $h=1,\ldots,406901$. The multiplier mix and the exponent schedule both changed. The test does not attribute any difference uniquely to one of them. Counting positions also omits the work already spent identifying the failed tables.

| Schedule | Points per form | Integer columns | Survivors | Kernel dimension | First splitting basis index |
|---|---:|---:|---:|---:|---:|
| Pooled | 3 | 1,220,703 | 0 | 0 | None |
| Pooled | 4 | 1,627,604 | 0 | 0 | None |
| Concentrated | 1 | 406,901 | 18 | 6 | None |
| Concentrated | 2 | 813,802 | 1,992 | 8 | None |
| Concentrated | 3 | 1,220,703 | 7,526 | 1,407 | 7 |

The [concentrated runs](pooled-concentrated.csv) returned the divisor 254361515276578079003 in a 1,273-term witness. The [saved terms](pooled-fresh-terms.csv) allow an integer-only check of the square product and gcd. Together with the two earlier successful cases, this supplies another 93 masses of [note 196](196-interval-masses.md) with the three schedules distinguished in the record. The products are generated examples. Nothing here establishes a polynomial worst-case choice of discriminant, number of positions or point count.

## Why the distinction matters

[The capacity theorem](247-span-capacity.md) counts exactly how many integers can close a relation of bounded rank. [The random-form theorem](248-random-forms.md) shows that unrelated, sufficiently diffuse classes with bounded probes will asymptotically fail to produce even one parity dependence with high probability at polynomial budgets. Here the next class is determined by the preceding class and $J$. That dependence places this schedule outside the theorem's hypotheses. The theorem and the finite comparison motivate studying the arithmetic of dependent powers. They do not establish that the dependence alone forces a split.
