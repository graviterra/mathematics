# What is already computable on the grid of denominator twice the modulus?

Research derivation • 14 December 2026

The step functions of [note 62](62-jump-recovery.md) admit exact arithmetic evaluation on a coarser grid. This is where the original distinction between a product of signs and access to the individual signs returns.

For odd $N>1$ put $P(t)=\sum_x\lfloor tx\rfloor\bmod2$ over proper nonunits $1\le x<N$, and $Z_r(t)$ for the corresponding subset with $(r/\gcd(x,N))=-1$. We write $\lambda_m(r)=[(r/m)=-1]$ and $\gamma_m(R)=[(m/R)=-1]$ for Jacobi sign bits. Take $R>0$ odd with $\gcd(R,N)=1$. All bit sums below are modulo two.

## 1. A complete-grid reciprocity identity

For every odd $m$ coprime to $R$,

$$
         \sum_{y=1}^{m-1}\left\lfloor\frac{Ry}{2m}\right\rfloor
                          \equiv \gamma_m(R)\pmod2.
$$

Indeed transpose the sum by counting the crossed integers $j=1,\ldots,(R-1)/2$. The number at each threshold is $m-1-\lfloor 2mj/R\rfloor$. The first term is even, and the parity of the remaining sum is the generalized Gauss lemma of [note 60](60-primitive-rank.md). This includes $R=1$.

For $t=R/(2N)$ inclusion-exclusion therefore gives

$$
 P(t)=\begin{cases}
        \gamma_N(R)&\text{at least two distinct prime factors},\\
        \gamma_N(R)+\gamma_p(R)&N=p^e .
       \end{cases}
$$

For the first line, the sum over the units is $\sum_{d\mid\operatorname{rad}(N)}\gamma_{N/d}(R)$. Each prime sign cancels since at least one other prime can be freely included in $d$. For a prime power the unit sum is $\gamma_p(R)$. Equivalently partition by gcd and sum complete grids. Testing for a prime power takes polynomial time by integer roots and primality testing. Thus the unweighted grid evaluation uses polynomial work with no supplied factors.

## 2. The weighted grid contains a second relationship

For $p^e\parallel N$ apply the complete-grid identity to $m=N/p^h$ at each $1\le h\le e$. Summing with the weight in section 5 of note 62 yields

$$
 \boxed{\displaystyle Z_r(R/(2N))=
 \lambda_N(r)\gamma_N(R)
 +\sum_{p^e\parallel N} \binom{e+1}{2}\lambda_p(r)\gamma_p(R).}
$$

The first bit product is directly available by the [Jacobi symbol laws](https://dlmf.nist.gov/27.9). The second expression records which two signs occurred on the **same** prime. In particular if every exponent is 0 or 3 modulo four the first product alone gives the answer. For squarefree $N$ and $R\equiv1\bmod4$, $R\equiv r\bmod N$, the two terms cancel by reciprocity and squaring bits. This last observation alone says little about independently varying $R$.

For $N=pq$ with distinct odd primes the formula simplifies to

$$
              Z_r(R/(2N))=\lambda_p(r)\gamma_q(R)+
                              \lambda_q(r)\gamma_p(R).
$$

By reciprocity write $u=(-1)^{(R-1)/2}R\bmod N$, so $\gamma_p(R)=\lambda_p(u)$ and likewise for $q$. Any desired unit $u$ can be represented by $R\equiv1\bmod4,\ R\equiv u\bmod N$ using CRT. Reducing a positive $R$ modulo $2N$ can change the sign for the weighted sum, so retain the chosen representative or account for an added integer slope.

**Exact relation to quadratic residuosity.** Given a unit $r$ of Jacobi symbol $-1$, for $u$ of Jacobi symbol $+1$ the two local bits of $u$ agree. The displayed cross term is their common value. It is zero precisely when $u$ is a square modulo $N$. Such an $r$ can be sampled with probability $1/2$ among units, as the Jacobi character is nontrivial on distinct semiprimes.

Conversely, with a quadratic-residuosity decision on Jacobi-positive units, both positive inputs give cross term zero. If exactly one is positive, use its common bit. If both are negative, replace $u$ by $ru$, which leaves the cross term unchanged by alternation and makes the replacement positive. Thus the weighted grid on semiprimes is equivalent to this decision, allowing random search for a negative unit in one direction. This does not establish a reduction from factoring to quadratic residuosity. The fine-grid denominator search of note 62 uses other slopes.

## 3. Direct correction near any of these points

Suppose a rational slope $z$ satisfies $|z-R/(2N)|\le X/(2N^2)$. A changed floor at $1\le x<N$ requires an integer $j$ with

$$
                 0<|Rx-2Nj|<X .
$$

The lower bound uses the coprimality of $R$ to $2N$. For each signed integer $c$ in this range there is just one candidate $x=cR^{-1}\bmod2N$. Discard $x$ outside $[1,N)$, test its gcd and recompute its actual floor change with the required weight. Deduplicate candidates if the range exceeds a period. This gives polynomial work for polynomial $X$ whenever the starting value is known. Also $\gcd(x,N)$ divides $c$, so if all primes exceed $X$ no proper nonunit can change. This last observation is a promise unless the required lower bound is established.

The grid has separation $1/N$ between successive odd numerators. A polynomial correction radius is only $O(\operatorname{poly}(b)/N^2)$. These neighborhoods leave most slopes untreated. Counting the grid points and multiplying by the neighborhood length bounds their total length in $[0,1]$ by $O(X/N)$. It would be incorrect to interpolate the missing parity on the basis of those evaluations.

## 4. Direct check

[The grid audit](jump-grid.csv) used all 255 odd integers from 3 through 511 and each positive odd $R<2N$ coprime to $N$. It checked 53,186 unweighted and 286,052 weighted evaluations by literal floor sums. The 29,160 cases with at least two prime factors all had even primitive contribution. All formula comparisons passed. [The replay guide](REPLAY.md) specifies the character inputs.

## 5. A deterministic choice of the fine-grid multipliers on semiprimes

The two adjacent fine-grid points around a *reciprocal* recover a partial count. Fix $1\le t\le\lfloor\sqrt{N-1}\rfloor$ integral and set

$$
              d=\lfloor(N-1)/t\rfloor,\qquad
              a=\lceil Q/d\rceil,\qquad Q=2^{2b+16}.
$$

Since $d\ge t$, the remainder in $N-1=dt+u$ satisfies $0\le u<t\le d$ and $\lfloor(N-1)/d\rfloor=t$. First check $\gcd(d,N)$ and accept any proper factor. Otherwise

$$
 P(a/Q)+P((a-1)/Q)
       =\#\{1\le y\le t:\gcd(y,N)>1\}\pmod2 .
$$

The interval $((a-1)/Q,a/Q]$ contains $1/d$ and no other reduced fraction with denominator below $N$. The summands that change are exactly $x=dy$, and $d$ is a unit. This also holds for $Z_r$ with the same Jacobi restriction transferred to $y$.

For $N=pq$ with distinct odd primes $p<q$, the resulting unweighted bit is exactly $\lfloor t/p\rfloor\bmod2$ since $t<q$. Try $t=1,2,4,\ldots$ capping at $\lfloor\sqrt{N-1}\rfloor$. The first trial reaching $p$ is strictly below $2p$, so it returns one. Between it and the previous zero, ordinary bisection locates $p$ exactly. A gcd split at any point also completes the search.

Thus in the semiprime case, even **paired values at adjacent multipliers** of the unweighted question suffice deterministically in $O(b)$ queries, with a polynomial converse by two floor sums. Specifically $P(z)$ is the sum of the two floor parities over $x=py,\ 1\le y<q$ and $x=qy,\ 1\le y<p$. This observation sharply distinguishes coarse-grid evaluation from the ability to answer very nearby pairs at freely chosen locations.

[The prefix audit](jump-prefix.csv) recovered all 18,181 distinct odd semiprimes through 100,000. There were 6,934 splits by an intermediate gcd and 144,894 paired queries. This particular check supplied each jump via the known denominator count $\lfloor p/d\rfloor+\lfloor q/d\rfloor\bmod2$ and verified it against $\lfloor t/p\rfloor\bmod2$. It did not independently scan the two full slope sums. The argument allowing only one small prime generally fails for products with more factors. The general random search in note 62 does not use that assumption.
