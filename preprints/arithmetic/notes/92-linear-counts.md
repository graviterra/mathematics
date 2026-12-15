# Counting a binary residue class using a product of linear terms only

Research derivation • 14 December 2026

Take the odd input $N$ with primary factors $P=p^e$ for $p^e\parallel N$ and $w$ such factors. Write $b$ for the bit length. This note removes the cutoff term inside the product of [note 91](91-binary-counts.md). An ordinary count answering
$$
                    [2^s\mid L_N(c)],\qquad L_N(c)=\prod_P(P+c)
$$
suffices for complete factorization. The definition by modular equations with one state and one terminal variable is given there. Only odd positive shifts of $O(b)$ bits are used. We need divisibility information alone, including when many primary factors share the same low digits. Fast generation of those bits remains open here.

## 1. The problem with a single evaluation

At depth $t$ fix an odd $r$ with $0<r<2^t$ and write $c=2^t-r$. Assume the ancestor sum $B=\sum_{j=1}^{t-1}m_j(r)$ of note 91 is known. Let $\mathcal T$ be the unknown set of blocks matching $r\bmod 2^t$, with $m=|\mathcal T|$. For each $u\ge0$,
$$
 V_u=\nu_2 L_N(c+2^t u)-B
   =\sum_{P\in\mathcal T}\left(1+\nu_2\left((P+c)/2^t+u\right)\right).
                                                               \tag{1}
$$
Indeed a mismatch at any earlier bit gives a fixed valuation less than $t$, and a match pays $t-1$ to the background. Therefore $m\ge1$ if and only if $V_0\ge1$. The test $V_0\ge a$ fails for general $a$. Even a single match $P=2^J-c$ gives $V_0=J-t+1$ if $J\ge t$.

## 2. Uniform clipped sums

For $a\ge2$ choose the smallest $h\ge0$ satisfying
$$
               2M-1>(a-1)a(h+1),\qquad M=2^h .
$$
Put $H=a(h+1)$. The exact test is
$$
       \boxed{m\ge a\quad\Longleftrightarrow\quad
       \sum_{u=0}^{M-1}\min(V_u,H)\ \ge\ a(2M-1).}                \tag{2}
$$
The truncation is on the **observed sum**, so there is no need to separate the blocks before applying it.

For any positive integer $y$ the sum of $1+\min(\nu_2(y+u),h)$ over $0\le u<M$ is $2M-1$. There are $M$ base contributions and exactly $M/2^j$ multiples of $2^j$ for each $1\le j\le h$. If $m\ge a$, keep any $a$ matching blocks and truncate each individual exponent at $h$. Their pointwise sum is at most $H$ and at most $V_u$. Summing proves the lower bound.

If $m<a$, the same individual truncation on all $m$ blocks gives total $m(2M-1)$. For each block at most one coordinate can have a valuation greater than $h$, since all offsets lie in a complete period modulo $M$. Even allowing the maximum observed value $H$ at each such coordinate gives an upper bound
$$
              (a-1)(2M-1)+(a-1)H<a(2M-1).
$$
This proves (2). Binary search for the clipped value uses questions with $s=B+j$ for $1\le j\le H$. The unusually large values of (1) are never needed. The search for $h$ stops with $M=O(a^2\log(a+1))$ since a sufficiently large constant times $a^2\log_2(a+1)$ rounded up to a power of two satisfies the inequality. Thus one threshold costs $O(a^2\log^2(a+1))$ questions.

## 3. Paying for the smaller branch

The algorithm is the tree search of note 91. Use (2) to determine $w$ by doubling $a$ from two to the first failing threshold, or to the factorial bound, then binary search. This costs $O(w^2\log^3(w+1))$ questions including the final search. The cases with only one block incur bounded cost at initialization.

At a visited node let $k$ be the number of unresolved blocks, and let $e=0$ or $1$ mark whether the parent representative is itself a block. The high child's total is its unresolved count and the low child's total includes $e$. Check first whether either unresolved side is empty. The thresholds are 1 and $1+e$, both bounded. For $k=1$ only the first check is necessary. When both sides have unresolved blocks, try successively $a=2,4,8,\ldots$, testing thresholds $a$ on the high child and $a+e$ on the low child. On a failure, determine that child's exact total by binary search in the indicated lower range. Subtraction gives the other total.

If the two unresolved sizes are $u,v>0$, these comparisons cost $O(\min(u,v)^2\log^3(w+1))$. The inequality $\min(u,v)^2\le uv$ is useful because each unordered pair of blocks can diverge at only one node. Consequently
$$
                \sum_{\rm splits}\min(u,v)^2\le\binom w2 .
$$
Nodes with only one continuing side cost a constant each and there are at most $b-1$ internal nodes. Altogether the count of yes-or-no questions is
$$
                 O\big(b+w^2\log^3(w+1)\big).
$$
The background bound from note 91 and $w=O(b/\log(b+1))$ give $s=O(b)$ even with $H$ added. The bound on $w$ follows by taking the last half of the factors of $(w+1)!$. All shifts have at most $b+O(\log b)$ bits. These are worst-case upper bounds and no optimality is asserted.

## 4. Cost observed

[Mode L](binary-counts.csv) returned the correct lists on all 16,383 odd inputs from 3 through 32,767, using 60,137 grids containing 1,251,832 positions. It used 5,956,020 threshold questions, of which 5,432,105 went to determining $w$. For comparison the quadratic formula of note 91 used 237,509 questions including initialization. The linear formula has a simpler counted system. The comparison measures the algorithms implemented in the audit.

[Direct tests](binary-direct.csv) generated the 20,652 distinct linear counts used on odd inputs through 1,023 by scanning the ring for idempotents and propagating counts. A second experiment [checked all original gcds](binary-gcds.csv) from the recovered blocks on the same range. The direct scan is exponential in bit length. On two distinct odd primes [note 93](93-binomial-lifts.md) shows why one can dispense with grids and the initial search entirely.
