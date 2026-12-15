# A middle window already suffices for balanced semiprimes

A limitation of concentrating only on the last coefficient is that the last quarter of the indices can be discarded entirely in a factoring reduction.

**Theorem.** Let $N=pq$ for distinct odd primes $p<q<2p$, with $b=\operatorname{bitlength}(N)\ge8$. Define

$$
 F=\lfloor b/2\rfloor,\qquad K=\lceil3b/4\rceil,\qquad L=K-F+1.
$$

A deterministic algorithm factors $N$ with at most $2L+3$ decisions $[N\mid C_iC_j]$ with **both** indices in $[F,K]$ and polynomial extra bit work. This is about $b/2$ queries. The diagonal is allowed. Each relevant local valuation uses at most one prime-power level. Thus, on this input family, removing the higher levels altogether leaves a problem sufficient for factoring.

The result is a reduction. It does not predict the decision bits.

## 1. What is visible in this window

We have $p^2>N/2\ge 2^{b-2}\ge2^K$ and $p>2^{F-1}$. Therefore all positions before $F$ are zero, and the two local words through $K$ consist exactly of the first $K$ binary digits of

$$
        u=1/p,\qquad v=1/q,\qquad u>v.
$$

The common word through $K$ is their bitwise AND. A diagonal decision reads one of its bits. For the proof, let $a$ denote the fractional number given by the AND of the two **infinite** binary expansions. Its first $K$ digits are exactly the word described above. Compare to

$$
       z=1/\sqrt N=\sqrt{uv}.
$$

Only $N$ is needed for the first $K$ digits of $z$. Use the integer square root of $\lfloor 2^{2K}/N\rfloor$.

Read diagonal entries in increasing order, stopping at the first position $d$ where the common digit differs from the digit of $z$. Since $a\le v<z$, it must be a zero against a one. If no such position occurs through $K$, then $a\le v<z$ confines $v$ to the known length-$K$ prefix of $z$. Proceed directly to section 3.

## 2. At most two candidate rows

Suppose the first differing bit of $u,v$ is at $k$ with weight $H=2^{-k}$. Their prior common prefix is $T$, the greatest multiple of $2H$ no larger than $z$. Both values belong to that prefix interval, as does $z$. At $k$ the larger value has a one and the smaller a zero.

Since $u/v<2$,

$$
 z-a=\frac{u-v}{\sqrt{u/v}+1}+v-a
 \ge\frac{u-a}{\sqrt{u/v}+1}>\frac25H.
$$

The last inequality holds because $a$ is obtained by deleting one-bits of $u$, including the bit of weight $H$. All positions before $k$ agree among $u,v,z,a$. If the agreement between $a$ and $z$ lasted through $k+2$ then their difference would be less than $H/4$. Hence $d-2\le k\le d$.

For each candidate in $[\max(F,d-2),d]$, form its own $T,H$ using $z$. Require a zero common digit and

$$
                   T+\tfrac25 H < z < T+\tfrac32 H.
$$

The lower inequality follows from $a\ge T$. The upper follows from $u<T+2H$, $v<T+H$ and the arithmetic-geometric mean inequality. All comparisons can be done by squaring positive integers after clearing denominators.

At most two candidates pass. If both $d-2$ and $d-1$ pass, the digits of $z$ at these positions are zero because the common digits there are zero and the first deviation is at $d$. The prefixes for $d-2$ and $d$ then have the same value. The lower bound for $d-2$ requires $z-T>(8/5)2^{-d}$, violating the upper bound for $d$. This rules out all three simultaneously.

For each candidate, provisionally set the digits of $v$ before $k$ to the prefix $T$ and its digit at $k$ to zero. Query the row $(k,j)$ for $k<j\le K$. At the true $k$, coefficient $C_k$ supplies exactly $p$, so this row gives all the remaining digits of $v$. Try section 3 for each proposed word. Accept only an actual proper factor of $N$.

The diagonal uses $d-F+1$ queries, and the rows use at most $2(K-d+2)$. Their sum is at most $2L+3$. A version with a single parallel batch can simply request all $L(L+1)/2$ pairs. The two-row result concerns the smaller adaptive count.

## 3. Finishing from a prefix

Let $M=2^K$ and $V=\lfloor Mv\rfloor$. A correct word gives

$$
              M/(V+1)<q\le M/V.
$$

The true $V$ is positive. Intersect with $\sqrt N<q<\sqrt{2N}$. Since $M/q\ge2$ in this range for $b\ge8$, $V\ge M/(2q)$. The full interval has width at most $2q^2/M<4N/M\le4N^{1/4}$. Skip zero, empty or oversized candidate intervals. No correct word is lost.

Use the univariate [small-root construction in note 08](08-two-intervals-and-small-roots.md) with $W=\lfloor\sqrt N\rfloor$ and centre at a known endpoint of this short interval. A true divisor $q$ is a root offset for a linear polynomial modulo a divisor of size at least $\sqrt N$. The construction lists it in polynomial time. Test actual divisibility. This last step is where the exponent $3/4$ enters. No lower bound on the number of bits required by other methods is asserted.

## 4. Check

Across all 8,407 odd distinct semiprimes with $8\le b\le20$ and $p<q<2p$, the test used 61,049 direct binomial decisions and found the correct interval in every case. In 192 cases the diagonal alone matched the computed prefix. In 5,533 cases just one candidate survived. In 2,682 cases two candidates survived, including 990 where the second row was needed in increasing index order.

For this small test the final integer interval was scanned directly. That scan would be exponential if substituted for section 3 at general bit length. [Counts by bit length](window-checks.csv) and the [replay guide](REPLAY.md) record this distinction. The large-polynomial checks for the separate small-root argument are in note 08.
