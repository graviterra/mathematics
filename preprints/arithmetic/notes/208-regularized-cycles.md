# Exact Gaussian coefficients after a local period, including prime powers

Research derivation • 15 December 2026

A zero modulo every prime need not be zero modulo the original integer. The [first-return search](207-first-return.md) provides enough data to compute the full residues of every Gaussian central coefficient requested in [note 206](206-gaussian-digits.md) within the same asymptotic bound. The important step is to separate the ordinary factorial from the change caused by repeated turns around a period. Once that factorial and a single partial turn are accounted for, **a polynomial of degree at most $2K-2$ in the number of complete turns suffices**, where $K$ is the nilpotence index of the return error. No prime factorization of a common-order component is required.

The fast geometric products use [Bostan and Yurkevich](https://arxiv.org/abs/2012.08656). Related work on higher-order root-of-unity behavior includes [Straub on a q-analogue of Ljunggren's congruence](https://arxiv.org/abs/1103.3258) and [Gorodetsky on q-congruences](https://arxiv.org/abs/1805.01254). The argument below is self-contained. No priority claim is made.

## 1. Exact cancellation

For a public unit $x$ and $L=2m$, let $U$ be the coefficient of $T^m$ in $\prod_{0\le j<L}(1+x^jT)$. Through the first occupied interval of note 207, $m$ is smaller than every local order, so we can use
$$
              U=x^{\binom m2}\prod_{j=1}^m
                         (1-x^{m+j})/(1-x^j)
$$
directly. Only denominators need to be units. The two products are geometric and each takes $\widetilde O(\sqrt m)$ ring operations using the blocks of note 207, with a final partial block if necessary.

Later queries arise only when the first interval covered all primes. Now work modulo one of the pairwise coprime factors $G=G_d$ supplied there, so every prime $p\mid G$ gives the same order $d$. Assume $L<pd$ for all these primes. This is exactly the range needed by the reader. Write
$$
   Q=x^d=1+\eta,\quad K=\min\{j\ge1:\eta^j=0\bmod G\},
   \quad B_r(V)=\prod_{j=1}^r(1-x^j V),\quad C=B_{d-1}(1).
$$
The nilpotence index exists and is at most the bit length of $G$ since every prime of $G$ divides $\eta$. Repeated modular multiplication finds it. The element $C$ is a unit.

For $n=hd+r$, $0\le r<d$, define
$$
 \begin{aligned}
 D_h&=\prod_{k=1}^h\left(
 \frac{B_{d-1}(Q^{k-1})}{C}
 \frac{1+Q+\cdots+Q^{k-1}}{k}\right),\\
 E(n)&=h!\,C^h D_h B_r(Q^h).
 \end{aligned}
$$
All these factors are units for $0\le n\le L$. Indeed $h<p$, each normalized geometric sum is one modulo $p$, and every exponent in an incomplete turn has residue between 1 and $d-1$.

Regard $x$ first as an indeterminate. In $F_n=\prod_{j=1}^n(1-x^j)$, take out $1-x^d$ from each multiple of $d$ using the finite geometric sum. All the remaining factors, without normalization, have product $E(n)$. Cancel the common powers of $1-x^d$ in $F_L/F_m^2$ **before** specialization. The Gaussian binomial product identity then gives
$$
 \boxed{\displaystyle U=x^{\binom m2}(-\eta)^{\lfloor L/d\rfloor-2\lfloor m/d\rfloor}
                      E(L)E(m)^{-2}\pmod G .}                    \tag{1}
$$
The exponent is either zero or one. We never invert $\eta$. When it is zero as a ring element, the zeroth power still means one. In fact (1) gives $\gcd(G,U)=\gcd(G,\eta)$ on an odd quotient and one on an even quotient. The exact unsaturated gcd therefore costs less than the full value.

## 2. Why only a few complete turns are needed

First suppose all integers through $2K-1$ are units modulo $G$. A single gcd with $(2K-1)!$ tests this. Work in $R[Y]/(Y^K)$ for $R=\mathbb Z/G$. Replace $Q$ by $1+Y$ in the definition of $D_h$ while keeping the $x$ in $B_r$ fixed. The geometric part of its $k$th factor is
$$
 \sum_{s=0}^{K-1}\frac{1}{s+1}\binom{k-1}{s}Y^s .
$$
For the other part, expand $B_{d-1}(1+V)/C$ at $V=0$ and substitute $V=(1+Y)^{k-1}-1$. A coefficient of $Y^s$ uses binomial polynomials in $k-1$ of total degree at most $s$. Thus the combined factor is $1+\sum_{s=1}^{K-1} a_s(k)Y^s$ with $\deg a_s\le s$.

Write $c_s(h)$ for the degree-$s$ coefficient in the product. Then $c_0(h)=1$, and for $s>0$,
$$
 c_s(h)-c_s(h-1)=\sum_{j=1}^s a_j(h)c_{s-j}(h-1),\qquad c_s(0)=0 .
$$
By induction the right hand side has degree at most $2s-1$. Discrete summation raises the degree by at most one. Indeed expand a polynomial of $h-1$ in $\binom{h-1}{j}$ and sum to get $\binom{h}{j+1}$. The required factorials are units. This proves $\deg c_s\le 2s$ over this possibly composite ring.

Substitute $Y=\eta$. The value $D_h$ is now polynomial in $h$ of degree at most $2K-2$. Evaluate $D_0,\ldots,D_{2K-2}$ as scalars by the original finite products, reusing the preceding value when incrementing the index. Then
$$
                 D_h=\sum_{j=0}^{2K-2}\binom hj\Delta^j D_0          \tag{2}
$$
with forward differences. This works for any requested $h$ in range. The sample positions may extend past the requested $h$ because they still have unit denominators. If the small-integer gcd test fails, some $p\le2K-1$ divides $G$. Since $d\mid p-1$ we have $L<pd<4K^2$. Direct coefficient multiplication in this case is polynomial in the bit length. This fallback uses no prime oracle.

When $K=1$, $D_h=1$ and $C=d$ in $R$. For the latter identity divide $T^d-1$ by the monic linear factors $T-x^j$ for $0\le j<d$ in turn. Their pairwise differences are units, so after each division the other roots remain roots. Removing $T-1$ and setting $T=1$ proves the identity.

## 3. Complexity

Each new sample costs one length-$(d-1)$ geometric product and polynomial overhead in the bit length $b$ of $N$. The last partial turn in $E(n)$ has length below $d$. The integer $h!$ is the only remaining long product. For $h\ge16$ take $B$ to be the largest power of two at most $\sqrt h$. Compute values of $P_s(t)=\prod_{j=1}^s(st+j)$ at $0,\ldots,s$, starting at $s=1$. Extending to $4s+1$ allows doubling by $P_{2s}(t)=P_s(2t)P_s(2t+1)$. At $s=B$ extend or restrict to $\lfloor h/B\rfloor-1$ and multiply these values and the fewer than $B$ leftover integers.

For an extension beyond $s$, Lagrange interpolation gives
$$
  P_s(t)=\left(\prod_{j=0}^s(t-j)\right)
           \sum_{j=0}^s\frac{(-1)^{s-j}P_s(j)}{j!(s-j)!(t-j)} .
$$
All arguments during extension are at most $h<p$, so these denominators are units. The sum is one convolution with the list of reciprocals, with zero in slot zero. Update the outside product by its endpoint ratio. Thus the factorial costs $\widetilde O(\sqrt h)$ ring operations. Smaller cases use direct multiplication.

Let $d_*$ be the minimum local order. After a full hit, $d<2d_*$ on every component, and note 206 gives $L<d_*(d_*+2)$. Hence $h<d_*+2$. Combining the component answers by CRT and accounting for at most $b$ samples of coefficient **lengths**, at most $b$ components, and $K\le b$, gives the whole transcript in
$$
                \widetilde O(\sqrt{d_*})\operatorname{poly}(b)
$$
bit operations. This also covers the first-return search and all earlier coefficients. A long logical product has been reduced to square-root work in the first return. The initial search, geometric tails, and ordinary factorial can still be exponentially long in $b$.

## 4. Experiments

In [the raw replay](regularized-raw.csv) all 10,491 residues matched full polynomial doubling. The five hashes agree with [the original census](gaussian-digits.csv). There were 382 coefficients after the first occupied interval in 265 input and base pairs.

[The independent component stress test](regularized-lifts.csv) deliberately continues past the reader's stopping point while respecting $L<pd$. It includes common-order composite components, separate components, and powers through exponent eleven. Across 24 inputs we formed 228 full central coefficients and checked 412 component values against (1). Of the 144 odd-quotient results, 108 were nonzero in the component despite vanishing at all its primes. Two components took the small-integer fallback. The largest modulus had 172 bits. The test supplied the component partition separately to isolate the formula. Neither the partition nor any prime was supplied to the original census reader.
