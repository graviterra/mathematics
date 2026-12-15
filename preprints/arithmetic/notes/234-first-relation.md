# Exact onset of a useful relation in a 111-bit walk

Research derivation and checkable certificate • 15 December 2026

The fixed stress input
$$
 N=2017446466392555580810906329815699,\qquad b=111
$$
is already resolved by [continued fractions](217-convergents.md). The question is why the [filtered class searches](231-filtered.md) failed, and what survives when we let the representatives supply their own common primes. This is a known control, not a new size record. [Note 235](235-residual.md) gives a simpler route on this input.

## Let the support emerge from the list

Use the prime three and $I=(3,1)$ in discriminant $-N$. For a stride $s$, compute $I^s$ by powering, then successive multiples by one product each. At index $i\ge1$ keep the reduced pair for $I^{si}$. Check the leading coefficient against $N$ by gcd. No test of smoothness against a predefined prime set is made.

In each round, for every current leading coefficient $a_j$ let
$$
 d_j=\gcd(a_j,\prod_{i\ne j}a_i).
$$
Compute all $d_j$ by a product tree and remainders modulo the squares. Repeatedly divide $a_j$ by its gcd with $d_j$ until coprime. If the remainder is greater than one, delete the original row. Otherwise keep it unchanged. Perform these deletions simultaneously and repeat to stability. In this signed integer problem even a private **square** prime power requires deletion. The parity-only rule of [note 214](214-square-kernel.md) would retain it.

**Prefix preservation.** A private prime makes the corresponding coefficient zero in every rational kernel vector. After the first deletion all such vectors are supported on the remaining list, so induction proves this at each round. Any dependence on an earlier prefix extends to the whole list by zero. Thus the full-list deletions preserve every prefix kernel, including the exponent sum. The [oriented gcd construction](229-reduced-powers.md) on the final list is also injective on the signed coordinates it compresses. Eliminating the surviving columns in original order locates the first successful prefix exactly. A dependent column with cancelling exponent can be discarded because its lifted column is already in the span.

## The transition

The stride $s=2^{111}$ was tried first. The cap was increased after failure, followed by four related stride comparisons. These are exploratory comparisons at two caps, with no independent sampling claim.

| Stride | Survivors at $8b^2$ | Survivors at $9b^2$ | First useful step | Nonzero terms |
|---|---:|---:|---:|---:|
| $2^b$ | 656 | 1,055 | 102,469 | 737 |
| $2^b+1$ | 378 | 953 | 107,339 | 767 |
| $2^b-1$ | 540 | 1,006 | 106,489 | 778 |
| $2^{b+1}$ | 543 | 940 | 108,076 | 766 |
| $N$ | 507 | 977 | 105,483 | 719 |

At 98,568 rows all five failed. On the first stride the 656 survivors used 679 atoms, with ten dependencies, all cancelling. At 110,889 rows all five succeeded. See [all rounds and order multiples](class-strides.csv). The first stride's larger list used 979 atoms. Before surviving column 977 there were 11 independent dependencies and exact rank 965. Appending column 977 preserved that rank and increased the lifted rank to 966. Its original step is 102,469. The shift in observed behavior is a finite rank transition. The table alone gives no scaling law.

## How to verify the first certificate

[The 737 signed terms](class-certificate.csv) give zero-based survivor slot, original step, reduced leading and middle coefficients, and integer multiplier. Recompute the pairs at the listed steps, refine their signed coordinates and sum with these multipliers. Every prime coordinate vanishes, while the absolute weighted sum of original steps times $2^{111}$ is the 290-bit $E$ on the second row of the stride table. PARI independently verified the class powers, including $I^E=1$. The largest multiplier has 164 bits. Computing the formal product of the ideals as an ordinary product of integers with these exponents is unnecessary.

For an independent verification of minimality we factored only the surviving leading coefficients, after the search. They gave 979 actual prime coordinates. Over the prime field of size 1,000,003 the first 976 columns had rank 965, the first 977 also had rank 965, and the latter with a step row had rank 966. These give **lower bounds** on rational rank. For the matching upper bounds the first 976 columns have 11 exact kernel vectors with distinct last nonzero positions and zero step sum. The certificate adds one more independent vector with nonzero step sum. This proves the exact ranks. The common stride may be removed from the step row over the rationals. Together with prefix preservation these checks prove the stated first index for this criterion on this walk.

All five multiples produced the same factor by the self-inverse form rule, giving
$$
 N=40072764027241861\cdot50344579800411959.
$$
The target three is square at both construction primes. The possible split in this case goes beyond the local nonsquare sufficient condition. All five 31-mass digests agree with the earlier continued fraction answer.

## What did not work

In a pilot with one consecutive power per step, neighboring rows could share almost their entire factorization because multiplication by three required no swap. Removing powers of the seed with their signed exponent correction and identifying identical or inverse representatives left 49,380 of the initial 98,568 rows. Private-prime deletion then left 21 rows and seven cancelling dependencies. A consecutive window beginning at $2^b$ left no rows after these two operations. Starting far away and taking a large stride are different experiments. The stride changes the multiplier at every step.

There is no proof that a polynomial number of steps suffices. Each step and the postprocessing are polynomial for a polynomial list. The unknown is whether an informative dependence must occur in such a list on every input.
