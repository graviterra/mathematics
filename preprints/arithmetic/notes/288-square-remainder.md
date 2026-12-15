# A square-root remainder changes which products the search can solve

Research derivation and finite checks • 15 December 2026

Let $N=pq$ with distinct primes $p<q\le Bp$. Put $M=\lfloor\sqrt N\rfloor$, $R=N-M^2$. Then $0\le R\le2M$, and
$$
                   M^2\equiv q-R\bmod(p-1).
$$
The term $R$ depends on both primes. It escapes the particular replacement $N\mapsto q$ used for polynomial exponents in [note 286](286-power-obstruction.md).

## 1. A polynomial-cost solution under a congruence

Suppose for some positive $i,j\le K$ we have $p-1\mid 2(iM^2-j)$. Then
$$
            k=\frac{2(i(q-R)-j)}{p-1}
$$
is a signed integer and $|k|\le 12BK$ for odd $p$, since $q\le Bp$, $R\le2\sqrt B p$ and $p\ge3$. More sharply $12Bi$ suffices when $j\le i p$ since the two terms obey $|i(q-R)-j|\le i(q+R)+j$. The algorithm can always use $12BK$. Multiplying through by $p$ gives
$$
                  k p^2+\big(2(iR+j)-k\big)p-2iN=0 .             \tag{1}
$$
Thus enumerating the indicated coefficients and checking the exact integer roots solves this family deterministically in polynomial time for polynomial $B,K$. Use the linear equation at $k=0$. It is harmless to reduce $(i,j,k)$ by their common divisor. With arbitrary $p$ it is not generally safe to require $i,j$ coprime in the initial divisibility unless an additional hypothesis permits it. The test family below explicitly uses coprime $i,j$.

There is also a short search in the power domain. Compare the lists $2^{2iM^2}$ and $2^{2j}$ modulo $N$ by [note 283](283-shifted-cover.md). If $p=2\rho+1$ with $\rho$ an odd prime, the order of 2 at $p$ contains $\rho$, since $p>3$. Thus **any** full collision gives $p-1\mid 2(iM^2-j)$ at its own indices. Recover those indices from the positive exponent difference by division with ceiling by $2M^2$ when $M^2>K$. Apply (1) with just those indices. A proper gcd already suffices. If $M^2\le K$, trial division through $M$ fits within the budget. With the congruence promise and this form of $p$, the complexity is $\widetilde O(BK+\log N)$ times polynomial bit factors. This includes the case of equal order levels.

## 2. What changes on actual inputs

The [remainder controls](square-remainders.csv) reuse the eight safe primes from [note 284](284-quadratic-powers.md) and choose new cofactors. First choose a root of $uM^2=v\bmod\rho$ at small coprime $u,v$ with $uv$ nonsquare. Try representatives $M$ slightly larger than $p$ and select a prime $q$ in
$$
                     M^2/p\le q < (M+1)^2/p .
$$
The solver is given $N$ and the public bounds. It computes $M,R$ itself. This is a designed family. Finding a prime in every such interval is not assumed.

All eight inputs through 518 bits were solved by the elementary quadratic search. Independently, every power comparison with $K=32$ produced a proper row gcd. For the same inputs, replacing $M^2$ by $N$ and by $N^2$ in the exponents produced no collision in either search even at $K=8192$. All three searches used the same base. The respective list sizes encode 1,024 and 67,108,864 pairs. The [exact means](collision-averages.csv) include all 248 corresponding directions under family floor. We verified the recovered pair against the construction and used that same pair to compute the means.

## 3. Why a different nonlinear input is not enough on its own

The following estimate applies even to some input transformations where the method of note 286 has no direct application. Use its balanced prime model. For each fixed $p$, let $T(p,q)$ take nonnegative integer values at most $C X$ with at most $b^{O(1)}$ possible $q$ per value. Here $C$ is fixed, $p,q\in[X,2X]$ and $b=\lceil\log_2(2X)\rceil$. For $T=\lfloor\sqrt{pq}\rfloor$ the interval in section 2 has bounded length, so this property holds. For a nontrivial fixed integer base $a$ of polynomial bit length, the probability of even one collision
$$
                 a^{2(iT^2-j)}=1\bmod p,\qquad 1\le i,j\le b^{O(1)}
$$
is at most $X^{-1/2+o(1)}$. The event conditions on $p\nmid a$ or may include the negligible exception of prime divisors of $a$. At either end of an unordered pair use the union bound when the transformation has the same property with the primes reversed.

To see this, fix $p$ and put $m=\operatorname{ord}_p(a^2)$. A collision forces $(iT)^2=ij\bmod m$. For any $u>0$, the number of roots of $z^2=u\bmod m$ is at most
$$
                         4^{\omega(m)}\sqrt{\gcd(u,m)}.
$$
Indeed at a prime power dividing $u$ completely the zero-root count is the prime to the floor of half the exponent. At a smaller valuation it must be even, say $2e$. Removing the prime to power $e$ leaves at most four unit roots with at most that prime to power $e$ free lifts each. For odd primes the unit roots are paired by sign by factoring the difference of the squares. At two the two factors have minimum valuation at most one for distinct odd units except when they agree up to sign modulo the full power, giving at most four possibilities in all cases. CRT gives the bound. Also $4^{\omega(m)}=X^{o(1)}$ by the elementary divisor estimate in note 287.

Each root permits at most $\gcd(i,m)$ values of $T\bmod m$. Since $m\le2X$, the conditional probability, counting all the indicated $i,j$, is bounded by $X^{o(1)}/m$. For the average over $p$, the number with $m\le U$ is at most $U^2 X^{o(1)}$ by the product of $a^{2k}-1$ for $k\le U$. Those with $m>\sqrt X$ contribute at most $X^{-1/2}$ to the average of $1/m$. Each dyadic block $U/2<m\le U\le\sqrt X$ contributes at most $U X^{-1+o(1)}$. Summation gives the claimed bound.

Thus this transformation reaches some new examples even though its fibers are too short to guarantee a collision on uniformly chosen primes. Any extension using this exact quadratic search with one such fixed base must either enlarge the choice of parameters, concentrate the values of $T$ much more strongly for fixed $p$, or find a different source of separations.
