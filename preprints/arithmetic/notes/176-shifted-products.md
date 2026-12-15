# Three ways to recover a shifted product

Research derivation • 14 December 2026

Write $N=PQ$ with integers $1<P\le Q$ and define
$$
 u=\gcd(P-1,Q-1),\qquad s=(P-1)/u,\quad t=(Q-1)/u.
$$
Suppose the squarefree part of $st$ is at most $b^C$ for fixed $C$, where $b$ is the bit length of $N$. This permits both $s$ and $t$ to have arbitrarily large prime factors. There is an unconditional polynomial-time split under this promise when $Q/P$ is polynomial in $b$, or, irrespective of balance, when
$$
                     u\ge N^{(\sqrt5-1)/4}/b^K                         \tag{1}
$$
for fixed $K$. Neither factor needs to be prime. More general sufficient regions are given below. The exponent in (1) is a crossing of two sufficient bounds, with no optimality claim.

The idea is to choose between reconstructing an integer near a square root and reconstructing a rational near twice a related square root. An increase in the ratio $Q/P$ makes the first problem harder, but can help the second.

## 1. Recovering the integer

Suppose $(P-1)(Q-1)=d M^2$ where $d$ is a positive integer on a public list. Once $M$ is known the sum $P+Q=N+1-dM^2$ determines the pair by a quadratic. It suffices to locate one root of one of these equations that yields a proper split. The identity
$$
 0<\sqrt{N/d}-M=\frac{P+Q-1}{d(\sqrt{N/d}+M)}
                       < 2\sqrt{Q/(dP)}                                  \tag{2}
$$
allows a direct polynomial search if $Q/P$ is polynomial in $b$. In particular all equal-width pairs with small squarefree part of $st$ are covered, regardless of $u$. For the same reason, if $(P-1)(Q-1)=d M^k$ for a known $k\ge2$, then
$$
       0<(N/d)^{1/k}-M\le 2(N/d)^{1/k}/P .
$$
Use the first term of the difference-of-powers denominator. This also gives a polynomial scan if $P\ge(N/d)^{1/k}/b^{O(1)}$. A polynomial list of positive $d,k$ suffices, and $k\le b$ covers $M\ge2$.

For the square case assume more specifically $st=d w^2$ so $M=uw$. The identity
$$
      N-1=u(ust+s+t),\qquad \gcd(st,ust+s+t)=1
$$
shows that $\gcd(M,N-1)=u$. Let $B=\lfloor\sqrt{N/d}\rfloor$. A search variable $y=B-M$ has a large linear agreement in the known modulus $N-1$ at residue $B$. Apply [note 30](30-mixed-residues.md) with the test $(N-1,X-B)$, trying dyadic radii. No estimate of $u$ is required by the algorithm. With $\beta=\log_N P$, $\gamma=\log_N u$, the score is at least $\gamma^2\log N$ and (2) bounds the log radius by $(1/2-\beta)\log N+O(1)$. Thus a sufficient condition is
$$
                     \gamma^2\ge 1/2-\beta-O(\log b/\log N),             \tag{3}
$$
where the allowed loss has a fixed specified constant. This branch only uses a known multiple of $M^2$ and the large shared divisor. It requires no character calculations.

## 2. Recovering the rational

Coprimality gives $s=d_1 a^2$, $t=d_2 c^2$ with squarefree $d_1 d_2\le b^C$ and $\gcd(a,c)=1$. Scan all such $d_1,d_2$ or simply all positive integers through the bound. On the correct pair put $d'=d_2/d_1$. Then
$$
                  Q=1+d' (c/a)^2(P-1).
$$
This is the $z=1$ case of [note 175, section 3](175-rational-readings.md), with the auxiliary integer there equal to $u d_1$. We want the reduced fraction $H/a=c(2P-1)/a$ near $2\sqrt{N/d'}$.

Let $R=\sqrt{Q/P}$. The ratio $c/a$ is within a polynomial factor of $R$ since $(Q-1)/(P-1)$ lies within a factor two of $Q/P$. By (4) of note 175,
$$
 a^2\left|2\sqrt{N/d'}-H/a\right|
       \le b^{O_C(1)}a^2(1/R+R/P)
       \le b^{O_C(1)}(P/R+R)/u .                                     \tag{4}
$$
For the first inequality use the lower bound $H/a\ge cP/a$ in the denominator, and for the second use $a^2\le P/u$. Thus the polynomial approximation list includes the desired fraction as soon as $u\ge\max(P/R,R)/b^{K'}$ for any fixed $K'$. The cubic of note 175 recovers $c$ and $P$. This is the sufficient region
$$
               \gamma\ge \max(2\beta-1/2,1/2-\beta)
                                   -O(\log b/\log N).                    \tag{5}
$$
In particular the second route can work where the first has an exponentially long interval and too little agreement to meet (3).

## 3. The crossover

Write $\lambda=(\sqrt5-1)/4$, the positive solution of $2\lambda^2+\lambda=1/2$. If $\gamma\ge\lambda$ then $\beta\ge\gamma$, so $1/2-\beta\le\lambda$. If $1/2-\beta\le\lambda^2$, (3) applies. Otherwise
$$
                         2\beta-1/2 < 1/2-2\lambda^2=\lambda,
$$
and (5) applies. A deficit of $K\log b/\log N$ in $\gamma$ changes each inequality by at most a fixed multiple of this amount and is covered by the two polynomial slack rules. This proves (1). The proof gives the union of (3) and (5) even below the uniform bound.

The power of $N$ in (1) is a condition on a hidden common divisor. The running time on this promise is polynomial in $b$, with exponent independent of $b$. The algorithm runs the branches together, so it does not have to decide which region contains its input.

## 4. Tests without the hidden parameters

For [twelve synthetic products](product-squares.csv) the only squarefree part tried was 1. Both shifted quotients were squares of primes exceeding $b^2$. The [recovery calculation](product-recovery.csv) received only the twelve integers in increasing order. It first tried $0\le y\le b$, then the cubic on continued-fraction convergents and finally a dimension-16 lattice at $N-1$.

* Four products of 112 to 152 bits had $y=1$.
* Four products of 375 to 493 bits gave no target convergent. The lattice found offsets from 321447 to 20905957. Its four stored polynomials satisfy the exact Taylor and norm inequalities.
* Four products of 376 to 489 bits had offsets from 38782111232106270 to 7168444157086773770994. Their actual single-linear-test scores missed the log radius of that offset by 31.5 to 42.2 bits. The cubic instead succeeded at convergent indices 17, 15, 13 and 13.

The evidence uses explicit special inputs to test the mechanisms separately. The score comparison at finite lengths does not rule out other parameters. [Note 177](177-perturbed-products.md) considers errors in the square relation. For a generic pair there is no reason shown here that a small squarefree part should exist. See [replay instructions](REPLAY.md).
