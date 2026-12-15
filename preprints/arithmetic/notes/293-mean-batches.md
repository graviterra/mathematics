# An average bound from a family of congruences

Research derivation and finite checks • 15 December 2026

**Scope.** For $X$ a power of two, fix any prime in $[X,2X)$ and draw a second uniformly among the other primes there. The following deterministic algorithm on their product $N$ computes all the [exact means](196-interval-masses.md) with mean bit cost $\widetilde O(X^{1/3})$, equivalently $\widetilde O(N^{1/6})$ on this scale, times polynomial costs for the public coordinates. It needs only $N$ and the same-width promise. This is a research derivation, without formal verification or a claim of priority. It is exponential in bit length. The estimate concerns the distribution of inputs. The algorithm verifies its results and has a slower fallback.

The comparison of fractions in modular exponents, the product tree of complementary exponents and the quadratic congruence come from [Erik Mulder and Markus Hittmeir, sections 2, 4 and 6](https://arxiv.org/pdf/2612.18542#page=3). Their worst-case one-sixth bound assumes their Conjecture 2.1. Here the approach is to count misses over one varying prime, vary the size of the auxiliary primes with the coefficient budget and share a single list across that budget. The counting argument does not assume independence of the factorizations of different linear forms.

## 1. Counting the exceptions

Take $1\le H\le 2\lceil X^{1/10}\rceil$. Let $M=\lceil(64X/H)^{1/3}\rceil$, and take the primes $m=3\bmod4$ in $[M,2M)$. Write $J$ for their count. Then $J\asymp M/\log X$ by the [prime number theorem in fixed progressions](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_pset9.pdf#page=7). Seek
$$
             m\mid ap-bq,\qquad 1\le a,b\le H,\quad (a,b)=1.
$$
Fix $q$ and vary $p$. Interchanging the roles by swapping $a,b$ works too. At each $m$ this is membership in a set of $D\asymp H^2$ residues. The coprime fractions are distinct because $H^2<M$ for large $X$, and at most $H^2\sum_{j\ge2}j^{-2}$ pairs are noncoprime. Let $T(n)$ count the moduli at which $n$ belongs to the specified set and let $\mu=\sum_m D/m\asymp D/\log X$.

Here is a short sieve proof that the proportion of primes with $T=0$ is $O(\log X/H^2)$. Write $\mu_0$ for the Möbius function. Set $Z=\lfloor X^{1/40}\rfloor$,
$$
 G=\sum_{r\le Z}\mu_0(r)^2/\varphi(r),\qquad
 \lambda_d=\frac dG\sum_{r\le Z,\ d\mid r}
               \mu_0(r/d)\mu_0(r)/\varphi(r).
$$
Then $\lambda_1=1$, $|\lambda_d|\le d$ and $G\ge\sum_{j\le Z}1/j$ by grouping the harmonic sum by radical and extending each group to infinity. Möbius inversion and the divisor sum for the gcd give
$$
 \sum_{d,e\le Z}\frac{\lambda_d\lambda_e}{[d,e]}
 =\sum_{r\le Z}\varphi(r)\left(\sum_{r\mid d,\ d\le Z}\lambda_d/d\right)^2
 =1/G,
$$
with brackets denoting lcm. Weight $(T(n)-\mu)^2$ on the interval by $(\sum_{d\mid n,\ d\le Z}\lambda_d)^2$. This nonnegative weight is one at primes. On multiples of $[d,e]$ the CRT gives the main term
$$
 \frac{X}{[d,e]}\sum_m (D/m)(1-D/m)
$$
for the unweighted square. Distinct moduli give exactly the product densities in the main term because they exceed $Z$. The error for a fixed pair $d,e$ is $O(J^2D^2)$ by counting one progression per ordered residue pair, also bounding the linear and diagonal terms. Thus the prime sum is at most
$$
 X\mu/G+O(Z^4J^2D^2)=O(X\mu/\log X).
$$
Indeed $Z^4 M^2 D/X\ll X^{-1/10}$ using $M^2D\ll X^{2/3}H^{4/3}$. Divide by $\mu^2$ and the number of available primes. The estimate is uniform in the fixed prime.

For polylogarithmic $H$ the proof also works in the fixed interval $[(4X)^{1/3},2X^{1/3}]$, contained in the interval of Conjecture 2.1 for the larger prime anywhere in the block. In particular $H=\lceil\log X\rceil$ suffices outside a proportion $O(1/\log X)$, even with the congruence restriction on $m$. This leaves a worst-case exception set.

## 2. Computing one batch from the integer

Obtain $X$ from the binary length by rounding $\log_2 N$ down to the next even integer and halving that exponent. Put $U=\prod_m m^2$, $K=\lfloor4XH/M^2\rfloor$. A true hit implies
$$
 S=ap+bq=c+k m^2,\quad c^2=4abN\bmod m^2,\quad 0\le k\le K .
$$
Compute both possible least roots by the exponent $(m+1)/4$ modulo $m$, checking the square and lifting by the inverse of twice the root. All small cases or common factors can be handled first. With a unit base $u$ put $z=u^U\bmod N$. Compare the common list $z^k$ with the points
$$
                 (u^{U/m^2})^{a+bN-c}\bmod N .
$$
The hit forces equality modulo $p$ since $a+bN-S=(p-1)(bq-a)$. All complementary powers are computed by building a product tree on the squares, starting with $u$ and raising each parent's value to the sibling product to reach a child. Each level costs $O(\log U)$ modular multiplications.

Test $\gcd(z^k-1,N)$ for $1\le k\le K$. A proper gcd finishes. If all are one the list has distinct entries at both primes. For every exact match modulo $N$ test $S=c+k m^2$ by the quadratic with roots $ap,bq$ and verify every proposed divisor. Discard that point on failure because a second matching index at either prime is impossible. Evaluate the monic product over the common list at all remaining points by product and remainder trees. A proper gcd splits. For a full gcd at a remaining point scan the list once for a proper gcd, which must exist since all exact matches were removed. Consequently a miss excludes every displayed witness. Accidental local matches can also split the input.

If instead the first nonunit gcd is full at $k$, the two local orders of $z$ agree. If $u^k\ne1\bmod N$, some $m$ has $(u^{U/m^2})^k\ne1\bmod N$, since the complementary exponents have gcd one. The local order of $u^k$ at some prime therefore contains $m$. That prime is 1 modulo $m$. Search the progression $1+mj<2X$ by splitting the index into two digits of radix $\lceil\sqrt{2X/m}\rceil$ and using the same monic products on the two digit lists. This costs $\widetilde O(\sqrt{X/m})$. Padding by one final block is harmless for large inputs.

Otherwise $u^k=1$ and $k$ is the exact order of $u$ at both primes. Accumulate the lcm of such orders over successive prime bases through $b_0^8$, with $b_0$ the bit length. If it reaches $M$, use the progression with this lcm. The lcm cannot stay below $M$ for all those bases at large $X$. The subgroup at $p$ contains the distinct products of $\lfloor(3/4)\log X/\log(b_0^8)\rfloor$ different such primes, each below $X$. By the prime number theorem and $\binom nj\ge(n/j)^j$ their number is at least $X^{21/32+o(1)}$. This is the small-generator count of [note 203](203-aligned-masses.md). The finite implementation also permits going to the fallback on exhaustion.

## 3. Cost and termination

There are at most $2JD$ points and one common list of $K+1$ powers. The batch cost, including the order branches, is
$$
               \widetilde O(M H^2+XH/M^2+\sqrt{X/M})
                   =\widetilde O(X^{1/3}H^{5/3}).
$$
Double $H$ from 1 up to the cap of section 1, then use the progression with step one in $\widetilde O(\sqrt X)$ if needed. The probability of reaching any batch after the first is bounded by the miss bound at the preceding height, regardless of dependencies between batches. The expected cost is bounded up to logarithmic factors by
$$
       X^{1/3}\left(1+\sum_{H=2,4,8,\ldots}H^{-1/3}\right)
              +X^{1/2-1/5}.
$$
The sum converges. This proves the claimed mean cost. The same calculation on the power $6/5$ of cost adds at most a logarithmic factor relative to $X^{2/5}$. The [earlier deterministic method](203-aligned-masses.md) can be run in parallel to preserve its worst-case guarantee. Exact means follow by the formulas of note 196 after the split.

## 4. Checks and limitations

The [140 generated products](mean-batches.csv) used two primes of the same bit width through 36 bits each. The search received only the product. Among 364 batch attempts the final answers comprised 123 splits by tree evaluations, ten verified exact matches, two splits by order and five fallbacks. All 4,340 directional mean pairs agreed with the prime references. For 59 inputs none of the attempted batches contained the stated sufficient divisibility relation in the reference orientation. The search is allowed to return a proper gcd for other reasons. The tests compare exact outputs and do not certify asymptotic timing or optimality. The full input distribution and the universal polynomial-time objective remain outside this result.
