# One ordinary rational sum determines every prime factor

Research derivation • 14 December 2026

The dyadic endpoints, alternating signs and the possibility of poles in [note 80](80-quadratic-prefix.md) can all be removed for another reduction. The price here is a higher power of the variable. [Note 82](82-small-degrees.md) lowers the degree by using several sums.

Let $N\ge 2$ have $b$ bits. Take the largest $w$ with $(w+1)!\le N$ and put $K=2w$. There are at most $w$ distinct prime factors since the $i$th smallest is at least $i+1$. Also $w\le b$.

**Theorem.** Computing the following single residue and factoring $N$ are equivalent under deterministic polynomial-time reductions:
$$
              V=\sum_{x=1}^{N}\frac{N^K}{N^K+x^{2bK}}
                      \pmod {N^K}.                             \tag{1}
$$
The reduction from factoring to (1) uses just one call for the original $N$. Each term is a rational number to be reduced before inversion. All operations except the evaluation of the complete sum have proved polynomial bit cost. Direct evaluation costs $N$ terms.

## 1. The local value

Fix any $p^e\parallel N$. If $p\nmid x$, the summand vanishes modulo $p^{eK}$. If $p\mid x$, then $x^{2bK}/N^K$ has valuation at least $(2b-e)K\ge eK$. Consequently the summand is one modulo $p^{eK}$. In particular all reduced denominators are units at every prime dividing $N$, including 2. There are $N/p$ contributing positions. Thus
$$
                      V\equiv N/p\pmod{p^{eK}}.                 \tag{2}
$$
This proves the easy direction by the Chinese remainder theorem. The counting divisor is the prime $p$ itself, even if $e>1$. In [note 71](71-local-residue.md) the corresponding divisor is the full prime power $p^e$.

For squarefree $N$ the reduction modulo $N$ is the arithmetic derivative $N'$ modulo $N$. Indeed, the Leibniz rule with $p'=1$ yields $N'=\sum_{p\mid N}N/p$ in that case, and every term except $N/p$ vanishes modulo $p$. See [Ufnarovski and Åhlander, How to Differentiate a Number](https://cs.uwaterloo.ca/journals/JIS/VOL6/Ufnarovski/ufnarovski.pdf) for the derivative. At repeated primes the ordinary derivative has multiplicity weights. Equation (2) is a higher precision prescription for a different calculation.

## 2. Turning one residue into exact integers

For $2\le j\le K$, let $[z]_m$ denote the least nonnegative residue. Then
$$
                 [V^j]_{N^j}=\sum_{p\mid N}(N/p)^j .           \tag{3}
$$
For each $p^e\parallel N$, all terms on the right except the $p$ term vanish modulo $p^{ej}$. The remaining term agrees by (2). The right side is already below $N^j$ since
$$
      \sum_{p\mid N}p^{-j}\le \sum_{n=2}^\infty n^{-2}
           <\sum_{n=2}^\infty\frac1{n(n-1)}=1 .
$$
Only the even $j$ are necessary. Put $s_i=[V^{2i}]_{N^{2i}}$ for $1\le i\le w$. Starting with $c_0=1$, compute
$$
                     c_j=-\frac1j\sum_{i=1}^j c_{j-i}s_i .
$$
These are Newton's identities for the polynomial with roots $(N/p)^2$, padded to degree $w$ with zeros. They follow by taking the logarithmic derivative of the product $\prod_{p\mid N}(1-(N/p)^2 z)$ and comparing coefficients. All divisions are exact over the integers. The coefficients have $O(wb+w)$ bits from the elementary symmetric sums.

Form $P(X)=\sum_{j=0}^w c_j X^{w-j}$ and remove powers of $X$. Recover the positive integer roots by bisection on $[0,N^2]$. At integer $t$, the sign variations of the nonzero coefficients of $P(X+t)$ count roots strictly greater than $t$. Descartes' rule is exact here because all roots are real. After removing powers of $X$, applying the rule also to $-X$ gives complementary bounds whose sum is at most the degree, so both are attained. Bisection for each ordered root therefore costs $O(b)$ shifts of a polynomial of polynomial size. Divide $N$ by the exact square root of each recovered root to get each prime, then use repeated division for its exponent. This also works when $N$ is prime, with a single root 1.

## 3. A two-stage alternative

The first sum
$$
             W=\sum_{x=1}^N\frac{N}{N+x^{2b}}\pmod N
$$
has the same local values as $V$ modulo $N$. Hence
$$
              M=N/\gcd(N,W)=\prod_{p\mid N}p .
$$
Indeed the local valuation of $W$ is exactly $e-1$ at each $p^e\parallel N$. For this squarefree $M$ take $J=2w(M)$ with the same factorial bound. Now use
$$
             \sum_{x=1}^M \frac{M^J}{M^J+x^{2J}}\pmod{M^J}.
$$
The proof of (2) holds with every exponent equal to 1. Recover the primes by (3) on $M$, then recover their multiplicities in $N$. This uses two evaluations with maximum denominator degree $O(b)$, in place of the single $O(b^2)$ degree in (1).

## 4. Where the information is in the ordinary real sum

The real rational sum in (1) is within $2/N^K$ of 1. Its first term falls short of 1 by $1/(N^K+1)$. With $D=2bK$, the positive tail is bounded above by
$$
       N^K\sum_{x=2}^\infty x^{-D}
       \le N^K 2^{-D}(1+2/(D-1))<2/N^K.
$$
The first deficit and the positive tail enter with opposite signs. Meanwhile even the residue modulo $N$ of (1) determines the squarefree kernel. An ordinary rounding argument cannot justify the modular result.

## 5. Checks

For all $2\le N\le1023$ the [complete sum table](complete-kernel.csv) records a direct evaluation of (1), 523,775 terms in total, and both stages of section 3. All 7,474 integer moments of (1) and 6,628 second-stage moments agreed with trial-factor sums, and the recovered prime sets agreed in both procedures. There were 399 inputs with a repeated prime. On $2\le N\le64$ the full rational sum was formed separately. The largest reduced denominator had 23,313 bits. The real and modular checks both passed. These calculations used the full range of summation.
