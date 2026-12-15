# A single description of both structured prime gaps

Research derivation • 14 December 2026

The two successful families in the [blind benchmark](138-blind-trials.md) were generated in quite different ways. They have a common property. A long stretch of the difference between their two factors can be omitted from a binary description. It can occur at the end or in the middle. The following comparison was devised after seeing the structured results. The eleven unsolved pairs were still hidden when the generator scored it.

## 1. What to measure

Write $a=\lceil\operatorname{bitlength}(N)/2\rceil$, $g=q-p>0$, and let $l(n)$ be binary length with $l(0)=0$. For $0\le d\le a$ take the nearest multiple of $2^d$ to $g$, breaking ties upward. Define
$$
 k_d=\left\lfloor g/2^d+1/2\right\rfloor,\qquad r_d=g-2^d k_d,
 \qquad C(g)=\min_d\left(l(k_d)+l(|r_d|)\right).
$$
This is a specific measure of the bits in two integers. A complete encoding would also store the sign, the position $d$ and one or both lengths, costing $O(\log a)$ further bits when $g<2^{a+1}$. No minimum over arbitrary programs is being taken.

* If the primes agree in their lowest $d$ bits, the remainder vanishes. The common bits themselves can be completely random. They cancel when the factors are subtracted.
* If the primes are $P-mU+r$ and $P+mU+s$ for $U=2^d$, their gap is $2mU+(s-r)$. For $|s-r|<U/2$ the two stored numbers are $2m$ and $|s-r|$. A negative remainder also accommodates a long block of ones below the cut by borrowing one from the higher block.

For the 1,024-bit shared-suffix product b512, the actual difference has 510 bits. It is divisible by $2^{288}$, leaving only 222 bits. For the 2,400-bit product d1200 the difference has 821 bits. At $d=802$ its nearest quotient uses 19 bits and the absolute remainder uses 436. So 455 bits suffice in the latter case even though the primes have only one common trailing bit.

## 2. The blinded comparison

The same independent generator scored the prescribed minimum over all $d$ using the unrevealed factors. The [group scores](gap-cost-score.csv) are rounded in the last two percentage columns here. The [public diagnostics](gap-cost-public.csv) record exact costs on the twelve recovered pairs. A value of $-1$ marks withheld information.

| Prime generation | Cases with $C(g)\le\lfloor a/2\rfloor$ | Minimum $C/a$ | Maximum $C/a$ |
|---|---:|---:|---:|
| Independent random candidates | 0 of 13 | 68.75% | 99.02% |
| Shared low bits | 4 of 4 | 39.06% | 43.36% |
| Near a grid with smaller offsets | 3 of 3 | 32.50% | 34.17% |
| Near a grid with larger offsets | 3 of 3 | 37.33% | 37.92% |

The threshold separated the **generation rules** in this sample. The two small random products recovered by the expanded multiplier search were above it, so it did not classify all successful splits. The relative costs in the eleven unsolved cases ranged from 68.75% to 99.02% in aggregate. The generator returned no per-input coordinates for these cases.

The product alone carries incomplete clues. Every shared-suffix example is one modulo eight because every odd square is one modulo eight. Four of the thirteen random products have that same residue. In group b512 the factors agree in 288 positions, but $N-1$ is divisible by just $2^4$ as its largest power of two. Here the low digits of $N$ are those of an unknown odd square. In groups C and D the public displacement from $2^{2a}$ is very small, with $2a-l(2^{2a}-N)$ from 80 to 761, compared with zero to three for the random group. The public displacement alone does not prove anything comparable about the individual offsets, as the [counterexamples in note 122](122-paired-cubic.md) illustrate.

## 3. Why random pairs seldom have this property

For any $0\le s\le a$ the number of positive gaps with $C(g)\le s$ is at most
$$
                         2(a+1)(s+1)2^s.                          \tag{1}
$$
For each $d$ and each possible quotient length $j\le s$, there are at most $2^j$ quotients and fewer than $2^{s-j+1}$ signed residuals. Count their combinations, allowing multiple descriptions of the same gap. This bound does not use primality.

Fix the first $a$-bit prime. Among distinct second primes of that width, at most twice (1) can give such a gap, allowing either order. There are $\Theta(2^a/a)$ primes of that width by the [prime number theorem](https://dlmf.nist.gov/27.12). Thus under the model of independent uniform primes of that width conditioned on being distinct,
$$
                   \Pr[C(g)\le s]=O(a^2(s+1)2^{s-a}).
$$
In particular the probability at half width is exponentially small. This model calculation is separate from the finite key generator's extra exponent restriction and probable-prime tests. It does not require assuming independent bits of primes or a conjecture on prime gaps.

A polynomial list of alternate fixed integer centers or shifts of the gap multiplies this counting bound by at most the list size if chosen independently of the second prime. The bound does not constrain a center chosen using the whole product. Such dependence is an important remaining possibility.

## 4. What follows computationally

The exact zero-remainder case has a [factor recovery algorithm](94-odd-gap.md) in the appropriate range. The [joint carry equations](140-tangent-carries.md) handle a different regime with nonzero remainders and more input structure. A small description by itself leaves exponentially many possible gaps. The half-width cutoff is a diagnostic, with no proof that it suffices for polynomial-time recovery in general. The outstanding task is to obtain usable information about the split from $N$ when the gap does not have this particular redundancy.
