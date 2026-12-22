# One geometric sum controls delay, margin and the optimal mixture

**Graviterra** · Quantitative reconstruction

A root competes with $m\ge1$ rivals on a finite set of probes. Write $g_{ij}$ for the root's score minus rival $i$'s score on probe $j$. A probe can be used repeatedly. A word of nonnegative integer counts $b$ wins against all rivals if $gb>0$ entrywise. Define
$$
 \tau(g)=\min\{\|b\|_1:gb>0\},\qquad
 \gamma(g)=\max_{p\in\Delta}\min_i (gp)_i
           =\min_{\pi\in\Delta}\max_j(\pi^\top g)_j .
$$
An empty minimum is infinity. The last equality is finite minimax, with $p$ a probability on probes and $\pi$ a probability on rivals. The root is outside the closure of the rivals precisely when $\gamma>0$, equivalently $\tau<\infty$. This uses strictness and rational approximation for the passage from real to integer frequencies.

We bound only the **positive gain** on each probe, $g_{ij}\le B$ with $B>0$. Negative gains need no lower bound. In particular this differs from bounding the range of each row by one, and from requiring every original score to lie in $[0,B]$.

## 1. The joint extremum

**Theorem 1.** Suppose no word of length at most $h\ge2$ can beat *any pair* of distinct rivals together. Set
$$
 q=h-1,\qquad T=T_h(m)=1+h+\cdots+h^{m-1}.
$$
If a joint win exists, then
$$
 \boxed{\qquad T\le\tau(g)\le\left\lfloor\frac{B}{\gamma(g)}\right\rfloor,\qquad
             \gamma(g)\le\frac B{T}.\qquad}                       \tag{1}
$$
In particular a single probability mixture of the rivals comes within $B/T$ of the root from below on **every probe**. Both extrema are attained simultaneously.

**Rigidity.** Under the pair prohibition, equality $\gamma=B/T$ holds exactly when, after ordering the rivals, the table contains all $m$ columns
$$
    c_j(i)=
    \begin{cases}
     0&i<j,\\
     B&i=j,\\
     -qB&i>j.
    \end{cases}                                                   \tag{2}
$$
Every other column either has no positive entry or is dominated coordinatewise by one of these columns. The optimal probe frequencies, aggregated over identical copies of each $c_j$, and the unique optimal mixture of rivals are
$$
        \boxed{\quad p_j=\frac{h^{j-1}}{T},\qquad
               \pi_i=\frac{h^{m-i}}{T}.\quad}                       \tag{3}
$$
All other columns get zero optimal frequency. Thus a real optimum reaching the bound determines an integer word of the earliest possible length.

### Proof of the upper bound on word length

The lower bound $\tau\ge T$ is the [short-subset theorem](histories.md#1-the-sharp-bound), applied to the positions of a winning word. Its proof permits unequal positive gains. To prove the other inequality, maximize the margin at a vertex of the linear program
$$
         gp\ge\gamma\mathbf 1,\qquad p\ge0,\qquad \sum_j p_j=1 .
$$
One can take a vertex on the compact optimal face. If $s$ entries of $p$ are positive, the remaining free coordinates together with the margin have dimension $s$ after normalization. So at least $s$ independent rival constraints must be tight, giving $s\le m$.

A single column is positive on at most one rival. A positive margin requires a positive column for each rival. Thus $s=m$ and on this support there is exactly **one** positive entry per row and per column. Index the columns by the rows where they are positive.

Scale to $a=(B/\gamma)p$ and put $b_j=\lfloor a_j\rfloor$. Each row loses strictly less than $B$ on rounding down, because only one term can hurt it. Since $ga\ge B\mathbf 1$, the word $b$ wins. This gives (1). It is the support restriction that converts the earlier [total positive shortfall bound](prior/mixture-fibers.md) into a **single-entry** bound. Minimax gives the simultaneous mixture, even when $\gamma\le0$. ∎

### Proof of rigidity

Suppose $\gamma=B/T$. Use the support just obtained and divide gains by $B$. Then $a=Tp$ has total $T$ and each row gains at least one. Ordinary flooring wins, so $a$ must be integral. Lower any one occupied count by one. The shorter word cannot win. All other rows weakly improve, so the corresponding diagonal entry is exactly one and its row total was exactly one.

At least one count is one. Otherwise lowering *all* the counts by one leaves each row with strictly positive total. Indeed its diagonal contributes one less, and at least one other entry on that row must be strictly negative for the original total to equal one. This contradicts minimality.

Put a unit-count column first. Its row has no losses on the remaining columns. For every $j>1$ use that column once and column $j$ exactly $q$ times. The first row wins, so row $j$ must incur loss at least $q$ on column one. Delete row and column one. The remaining row totals are therefore at least $h$. The remaining count is $T-1=hT_h(m-1)$. The smaller table has the same prohibitions and its margin is at least $1/T_h(m-1)$. By (1) this is equality.

Induct on $m$, starting with a single column of gain one. On the remaining support all normalized totals at the optimum are equal by the same single-decrement argument, so all original totals there after deletion were exactly $h$. The losses from column one were exactly $q$. Induction gives (2) and the forward powers in (3).

Conversely (2) yields the indicated optimal word and a gain of $B$ on every row at that word. For any extra column positive on row $i$, pair it with $q$ copies of each later canonical column $j$ in turn. The root still beats $i$, so the extra column must pay at least $qB$ on each later $j$. It has nonpositive entries on all earlier rows and gain at most $B$ at $i$, hence is dominated by $c_i$. Direct substitution now gives $\pi^\top c_j=B/T$ for every $j$ with the weights in (3). Since all mixture weights are positive, every genuinely different extra column scores strictly below $B/T$ in this mixture. Only copies of the canonical columns can be used optimally. The positive optimal frequencies and mixture force equality in all constraints on these columns and rows. The two triangular systems have the unique solutions (3) after aggregating copies. ∎

## 2. A numerical example and the limits of reconstruction

With $h=3$, $m=3$ and $B=1$ the table and its two optimal probability vectors are
$$
  g=\begin{pmatrix}
   1&0&0\\
   -2&1&0\\
   -2&-2&1
  \end{pmatrix},\qquad
  p=\frac1{13}(1,3,9),\qquad
  \pi=\frac1{13}(9,3,1).
$$
Every pair needs at least four copies because using a positive column for the earlier row costs two on the later row. More generally (2) requires at least $1+h$ copies for each pair. The joint win here first occurs at thirteen. Each row at the word $(1,3,9)$ gains exactly one. Each probe against the mixture gains exactly $1/13$.

**The delay alone does not imply the equality classification.** For $h=3,m=2$ the columns
$$
 (4,-1),\quad (1,0),\quad (-2,1),\quad (-2,1)
$$
give the earliest possible joint win at four, as [checked in the equality discussion](histories.md#3-equality-and-near-equality). They have no canonical pair with $B=4$. Their exact continuous margin is $1/4$, certified by frequencies $(0,3/4,1/4,0)$ and rival mixture $(1/4,3/4)$. The distinction between the first strict win and its size is observable.

**The final closure alone does not even determine the delay.** In (2) append a private probe for each rival, on which that rival scores one, the root and all other rivals zero. Such probes never help the root and expose each rival against everyone else. The root wins eventually for every $h$. The final closure is the identity for every $h$, and the first joint win runs through $T_h(m)$. For $m\ge2$ this is unbounded. At each fixed $h$ the optimal margin simultaneously shrinks as $B/T_h(m)$, provided the private columns are scaled within the stated gain convention.

## 3. Graphs give the same link

Let $G$ be a graph on the rivals. Keep the assumption that a probe is positive on at most one row, and prohibit short pair wins only along edges. Put $M_h(G)$ for the smallest achievable joint word length. Let $\Gamma_h(G)$ be the supremum of the continuous margin over these tables with $g_{ij}\le1$. For an acyclic orientation $D$ let $P_q(D)$ count all directed paths, including single vertices, with weight $q^\ell$ for a path of $\ell$ edges.

**Theorem 2.**
$$
 \boxed{\qquad M_h(G)\le 1/\Gamma_h(G)\le\min_D P_q(D).\qquad}        \tag{4}
$$
In particular all three quantities coincide in the following cases.

* On comparability graphs their value is the sum of $q^{|C|-1}$ over nonempty cliques $C$.
* If every edge of a finite simple graph is subdivided into a path of at least two edges, with mutually disjoint new interiors, the value is
$$
 |V(G)|+q|E(G)|+q^2\big(|E(G)|-\operatorname{MaxCut}(G)\big).
$$
* When $h=2$, they coincide for all graphs.

For each fixed nonempty graph, even when the bounds do not coincide,
$$
 \boxed{\quad
 1+\lim_{h\to\infty}\frac{\log M_h(G)}{\log h}
 =1+\lim_{h\to\infty}\frac{-\log\Gamma_h(G)}{\log h}
 =\chi(G).\quad}                                                  \tag{5}
$$

**Proof.** The sparsity and rounding proof of (1) needs only the single-column restriction, so $M_h(G)\le1/\Gamma_h(G)$. For an orientation let the column at $i$ have gain one on $i$, loss $q$ on its out-neighbours and zero elsewhere. The total weight $a_i$ of paths ending at $i$ satisfies
$$
 a_i=1+q\sum_{j\to i} a_j.
$$
The column counts $a_i$ therefore give exactly one on every row. Dividing by $P_q(D)$ proves the second inequality. Weights of paths **starting** at $i$, divided by the same total, give a dual mixture scoring $1/P_q(D)$ on every column. Thus the path construction simultaneously certifies the integer and real costs. The [graph lower bounds](histories.md#4-when-only-some-pairs-are-prohibited) prove the exact cases above. Finally the [coloring argument](histories.md#6-the-delay-exponent-recovers-chromatic-number) gives a lower bound of order $h^{\chi(G)-1}$ for $M_h(G)$ and an orientation with path count of the same order, proving (5). ∎

For instance the five-cycle has $M_h=1/\Gamma_h=5h+(h-1)^2$. It has no triangles, yet the margin decays quadratically. More generally the exponent in (5) is a property of the full pair pattern. It can exceed the largest-clique obstruction by arbitrarily much.

## 4. What is certified

This note combines the [short-subset proof](histories.md), the [one-mixture interpretation](prior/mixture-fibers.md) and the linear-program support bound used in the [frequency estimates](frequency-cost.md). Equations (1)–(5) are written mathematical deductions. The earlier Lean checks of the mixture theorem do not certify the new sparse-support argument or the delay theorem.
