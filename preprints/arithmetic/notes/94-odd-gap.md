# A direct decision when the difference has small odd part

Research derivation • 14 December 2026

The unknown factor sum in [note 93](93-binomial-lifts.md) is particularly constrained when the two factors agree for many binary digits. This gives a direct algorithm from $N$ on a family described by **one inequality**. It never evaluates a counting oracle or a binomial coefficient.

**Theorem.** Let $N=pq$ for distinct odd primes and let $\operatorname{odd}(r)$ remove all powers of two from a nonzero integer $r$. For any fixed nonnegative integer $K$, one can factor $N$ deterministically in polynomial time in $b=\operatorname{bitlength}(N)$ whenever
$$
             \boxed{|\operatorname{odd}(p-q)|\le b^K N^{1/4}.}       \tag{1}
$$
No ratio bound and no value of $\nu_2(p-q)$ is supplied. This decides all $[N\mid C_i C_j]$ on the family by [note 01](01-signatures.md). The splitting argument also works for any nontrivial pair of odd factors with product $N$ satisfying (1). A split on a general composite can require further work on the resulting components.

This is a residue restriction of [Fermat's difference of squares method](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/mollin.pdf#page=180). The proof is elementary. No claim of priority is intended.

## 1. Every shared digit has two effects

Write
$$
 A=(p+q)/2,\qquad B=|p-q|/2=2^d h,\quad h\text{ odd}.
$$
Then $A^2=N+B^2$. First the odd square satisfies $h^2\equiv1\bmod8$, so
$$
                  A^2\equiv N+4^d\pmod{8\cdot4^d}.              \tag{2}
$$
Second
$$
       0<A-\sqrt N=\frac{4^d h^2}{A+\sqrt N}
                     \le \tfrac12\,4^d b^{2K}.                 \tag{3}
$$
Increasing $d$ by one multiplies the allowed search width by four. It also multiplies the modulus in (2) by four. Those effects cancel in the number of candidates. This is useful when the factors have very different ordinary sizes despite being congruent to high precision at two.

## 2. Direct algorithm

Try each $d=0,\ldots,b-1$. Generate the roots of (2) by starting with the single residue modulo one and trying each of the two lifts at the next bit. At $d=0$ only modulus eight is needed. For positive $d$ the target is odd. An odd square has at most four roots modulo $2^u$ for $u\ge3$. For two odd roots $x,y$, the numbers $x-y,x+y$ are even and one is exactly twice an odd number. Their product is divisible by $2^u$, so $x$ agrees with $y$ or $-y$ modulo $2^{u-1}$. This also bounds every intermediate lifting list. No factorization of $N$ is needed.

In each resulting residue progression check all integers $a$ in
$$
   \left[\lceil\sqrt N\rceil,\ 
   \min\left(\frac{N-1}2,\ 
     \lfloor\sqrt N\rfloor+\left\lceil4^d b^{2K}/2\right\rceil\right)\right].
$$
The upper cap excludes the trivial pair $1,N$. Each nontrivial pair of odd factors satisfies the cap since $(p-1)(q-1)\ge4$. Test $a^2-N$ for a square by integer square root, and verify the resulting factors $a\pm\sqrt{a^2-N}$. Equations (2) and (3) put the desired $A$ on the list for the correct $d$. The number of square tests is $O(b(1+b^{2K}))$ and the direct independent root lifts use $O(b^2)$ elementary modular tests on $O(b+\log b^K)$ bits. One may check squares of primes separately. Outside the guarantee, failure to find a factor gives no answer to the binomial question.

**Extra consequence.** The same algorithm can be run on $M=uvN$ for any of a polynomial list of known positive odd multipliers $u,v$ of polynomial bit length. For a pair $up,vq$ satisfying (1) with $M$ in place of $N$ the search will visit their half sum. Use the gcd of each extracted factor with $N$, continuing on trivial gcds. When $u,v$ are coprime to $N$, the indicated pair gives proper factors. This covers some scaled differences as well.

## 3. Direct evidence and limitations

* In the [census](gap-small.csv) of 18,181 distinct odd semiprimes through 100,000, 854 met (1) for $K=0$. The search hit all 854 and a further 165, with 17,162 misses. It tried 10,345 candidate squares across the entire census. On the hits the two local valuation calculations agreed for the complete index ranges, giving 231,600 ordered decisions and 81,416 positive results. The larger coverage than (1) reflects the conservative inequality and integer rounding.
* The [first constructed set](gap-large.csv) has eleven semiprimes through 2,047 bits with both prime factors congruent to one modulo a large power of two. At 2,047 bits an unfiltered consecutive half-sum search would use a **1,020-bit number of candidates**. The algorithm tried 122 candidate squares, in addition to the root lifting. This count is specific to the constructed example.
* The [second constructed set](gap-dense.csv) has seven semiprimes through 1,021 bits. Here the common low bits are not fixed to the residue one. In the largest row the two primes agree on at least 255 low bits, with 119 ones among those 255. The search tried 72 candidate squares. The trial routine for both sets received only the product, with $K=0$.

The large inputs were constructed to satisfy (1). They do not benchmark arbitrary semiprimes. The proof of primality for their factors can be replayed by modular powers and gcds as detailed in [REPLAY](REPLAY.md). [Note 95](95-gap-progressions.md) allows a nonzero offset in the low digits and another in the high digits. It uses a lattice in place of the final square scan.
