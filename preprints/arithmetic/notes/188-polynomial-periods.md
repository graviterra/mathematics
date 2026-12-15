# A limit on exponents built from the input and its integer square root

Research derivation • 14 December 2026

[Note 116](116-exponent-limits.md) permits rounding and errors for a fixed degree. Here the degree grows, and even an arbitrary polynomial in two inputs $N,\lfloor\sqrt N\rfloor$ is allowed. We bound the entire common part of the exponent and a local group order. This is a counting result independent of zero hypotheses.

## 1. Statement

Take distinct primes $p,q\in[X,2X)$, $N=pq$, $b=\lceil\log_2(4X^2)\rceil$. Fix $0<\theta<1$, $0<\eta<\alpha<\theta/2$ and $K>0$. For the box allow a predetermined dictionary of nonzero polynomials in $\mathbb Z[V,Y]$. The sum of their degrees, their number and the total bit length of their coefficients are each at most $\exp(b^\eta)$. Set $y=\lfloor\sqrt N\rfloor$. Permit any positive $E$ all of whose prime factors divide at least one **nonzero** evaluated dictionary member at $(N,y)$. One may select members adaptively, take products, divisors, gcds and arbitrary powers. An identically zero output supplies no prime factors.

**Claim.** Except on a fraction $\exp(-\Omega(b^\alpha))$ of the ordered prime pairs, simultaneously for both $v=p,q$, all $1\le h\le b^K$ and every such $E$,
$$
                       \gcd(E,v^h-1)<\exp(b^\theta).
$$
This permits different lists for each input bit length in the box by taking their union with slack in $\eta$. All constants may depend on the fixed parameters. The proof counts integer cofactors before the final restriction to primes.

## 2. Large primes and the rounded graph

Let $T=\exp(b^\alpha)$ and $M=\lfloor T^{1/4}\rfloor$. Call a prime $r>T$ exceptional if it divides the content of a dictionary member. There are at most $\exp(b^\eta)$ such primes. For any one, $r\mid p^h-1$ allows at most $h(X/r+1)$ choices for $p$. The total proportion is negligible at our scale.

Fix $p,h$ and any other $r>T$ dividing $p^h-1$. There are $O(b^{K+1})$ choices of $r$. Reduce the product of all dictionary polynomials evaluated at $(pV,Y)$ modulo $r$. This is a nonzero polynomial of total degree $D\le\exp(b^\eta)$ since $p$ is invertible. We bound how often it vanishes at $(q,\lfloor\sqrt{pq}\rfloor)$.

Partition the cofactor interval into consecutive blocks of length $M^2$ with a possible shorter last block. For $f(u)=\sqrt{pu}$, the slope is bounded and $|f''|\asymp X^{-1}$. At the left endpoint $w$ choose $1\le d\le M$ and an integer $a$ with $|df'(w)-a|\le1/M$ by pigeonholing. On that block
$$
           d\lfloor f(q)\rfloor-aq
            =df(w)-aw+O(d+M+M^5/X).
$$
Thus only $O(M)$ integer intercepts occur. On each corresponding line the polynomial has at most $D$ zeros unless it vanishes identically along that line. Residues of $q$ within a block are distinct since $M^2<r$.

A contained line must give a linear factor over $\mathbb F_r$, so there are at most $D$ exceptional slopes. Fractions $a/d$ from the construction which are distinct over the rationals are distinct modulo $r$, because the cross differences are $O(M^2)<r$. For each exceptional slope the eligible left endpoints have derivative within $1/M$ of one fixed real number. By monotonicity and the lower curvature bound they occupy an interval of length $O(X/M)$. These blocks together cost $O(D(X/M+M^2))$ integers. The other blocks contribute the same bound by the line count. This also covers a nonzero constant polynomial, which has no roots.

Summing over $h,r$ leaves a fraction at most $\exp(-\Omega(b^\alpha))$. Outside that set **every common prime is at most $T$**, even when the list choices and powers depend on the pair.

## 3. Small prime powers cannot supply the missing size

Set $D_0=\exp(b^\theta)$. If the common part has size at least $D_0$, multiply its prime factors with repetition until the running product first reaches $D_0$. This gives $d\mid p^h-1$ supported at primes through $T$ with $D_0\le d\le D_0T<X$. Let $g_h(d)$ count the $h$th roots of unity modulo $d$. As in [note 116](116-exponent-limits.md), it is multiplicative and at a prime power $\ell^j$ is at most $2h$, with equality to $\gcd(h,\ell-1)$ for $\ell\nmid h$. Counting all integers in the interval for $p$ gives an upper bound
$$
 2X\sum_d g_h(d)/d
 \le 2X D_0^{-1/\log T}
 \prod_{\ell\le T}\left(1+\sum_{j\ge1}
               g_h(\ell^j)\ell^{-j(1-1/\log T)}\right).
$$
The primes dividing $h$ contribute $O((\log b)^2)$ to the logarithm of this product. The others contribute at most a constant times
$$
  \sum_{\ell\le T}\frac{\gcd(h,\ell-1)}\ell
   \le \sum_{e\mid h}\varphi(e)\sum_{1\le j\le T/e}\frac1{1+ej}
   \ll \tau(h)(1+\log T)=b^{\alpha+o(1)} .
$$
Here $\ell$ denotes primes, $\ell^{1/\log T}\le e^{1}$ with the exponential base, and the divisor bound $\tau(h)=b^{o(1)}$ holds uniformly in this range. The negative logarithmic term $-b^{\theta-\alpha}$ dominates. Sum over $h$, swap $p,q$, and divide by the count of prime pairs. The prime number theorem costs only a polynomial in $b$. This proves the claim.

## 4. Consequences and tests

Include the primes through the cutoff $L$ in [note 187](187-return-grid.md) and the polynomial $V-1$ in the dictionary. Then $U$ there is supported, and for almost all balanced pairs each $t_p$ is at least $(X-1)/\exp(b^\theta)$. No answer of the allowed type can cover even one $t_p$, since the product with $U$ is still supported. Hence on those pairs it cannot meet the required hit count on the grid. This conclusion about the grid uses the generation assumption G of that note. The same counting proof with $h=2k$ excludes covering $p^k+1$ at any fixed $k$ for almost all pairs.

For a [finite test](polynomial-misses.csv) use the actual bit length $b$ of each of the eleven synthetic products from [note 183](183-width-tests.md), and form
$$
 E=\operatorname{lcm}(1,\ldots,4096)^b (N-1)
   \prod_{i=1}^{\lfloor\sqrt b\rfloor}(N^i-1)
   \prod_{j=-b}^{b}(N+j).
$$
All eleven gcds of $2^E-1$ with $N$ were 1. This alone certifies that no prime factor had $p-1\mid E$. In the largest test $E$ had 8,716,496 bits. These finite misses include six inputs split by the earlier elliptic tests. They give no estimate of an asymptotic constant.

The theorem permits polynomial expressions involving one rounded square root. It gives no such bound for a modular remainder with input-dependent quotient, arbitrary nested floors, arbitrary bit circuits or a dictionary chosen from the actual factors. The estimates are distributional. They do not exclude entire exceptional families.
