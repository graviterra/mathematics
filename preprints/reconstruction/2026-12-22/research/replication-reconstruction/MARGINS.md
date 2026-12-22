# How much margin can a finite experiment miss?

**Graviterra** · Independent composition

[Research guide](CONVEXITY.md) · [Transpose duality](DUALITY.md) · [Probe counts](PROBES.md) · [Three-probe plateaus](PLATEAU-THREE.md)

A candidate can remain hidden through a long prefix even when it will be a strict winner later. The **size of its best possible win per copy** has an exact bound. The cases of equality explain why a single temporary implication can involve exponentially many indispensable rivals.

Take a root $z$, $m\ge1$ rivals and $d\ge1$ real primitive tests. Write $V_{ij}=s_j(i)-s_j(z)$. Let $P_d$ be the probability simplex and $Q_{d,N}$ the frequencies of all nonempty words of length at most $N$. Put
$$
 g(w)=-\max_i(Vw)_i,\qquad
 \gamma_\infty=\max_{w\in P_d}g(w),\qquad
 \gamma_N=\max_{w\in Q_{d,N}}g(w).
$$
A positive value means the root strictly beats the entire family. A real frequency suffices in the first formula since a strict inequality survives approximation by rational frequencies. Equivalently $\gamma_\infty$ is the supremum over all words. The comparison is per copy so that different costs are comparable.

Measure the range **within each rival's difference row** by
$$
 R=\max_i\big(\max_j V_{ij}-\min_j V_{ij}\big).
$$
Adding a constant to all labels on a test leaves $V$ unchanged. Different rivals can be at very different score levels even if $R$ is small.

## 1. Sharp bound

For $N\ge1$ an integer put
$$
 k=\min(N,\lfloor d/2\rfloor),\qquad
 \rho(d,N)=\frac{k(d-k)}{dN}.
$$
Then
$$
 \boxed{0\le\gamma_\infty-\gamma_N\le R\,\rho(d,N).} \tag{1}
$$
This is sharp for every $d,N$, even with every shorter word available. If $d\ge2$ and $R>0$, **equality requires at least $\binom dk$ distinct rivals**, and that many suffice. With one probe or constant difference rows the loss is zero.

For example, when $d=2$ the largest missed margin is $R/(2N)$. For $d=6$ and $N\ge3$ it is $3R/(2N)$, and attaining it needs at least 20 rivals.

**Rounding.** For $w\in P_d$ write $Nw=h+r$ with $h$ integral and $0\le r_j<1$. The integer $t=\sum_j r_j$ is at most $\min(d-1,N)$. Round up the $t$ largest remainders, indexed by $T$, and round down the rest. The resulting $q=(h+\mathbf1_T)/N$ has cost at most $N$ and total variation distance
$$
 \operatorname{TV}(w,q)=\tfrac12\|w-q\|_1
 =\frac{t-\sum_{j\in T}r_j}{N}
 \le\frac{t(d-t)}{dN}\le\rho(d,N). \tag{2}
$$
The selected remainders have average at least the overall average. For any row $v$, subtract its minimum to get
$$
 v\cdot(q-w)\le (\max v-\min v)\operatorname{TV}(w,q).
$$
Apply this to an optimal $w$ for $\gamma_\infty$. This proves (1).

The fixed-denominator simplex quantization formula in the range $N\ge\lfloor d/2\rfloor$ appears in [Reznik, Proposition 2, equation (19)](https://arxiv.org/pdf/1008.3597#page=3) in $\ell_1$ units. Equation (2) includes the restriction $t\le N$ needed for small budgets. The next argument shows that the **union** of the grids through $N$ has the same worst radius. It also identifies the score patterns forced by equality in the observation problem.

**Rigidity at equality.** Suppose $d\ge2$, $R>0$ and equality holds. For any optimal $w$, both inequalities in (2) must be equalities, so $0<t<d$, $t(d-t)=k(d-k)$ and $r_j=t/d$ for all $j$. Every $t$-set $T$ now gives an equally near rounding $q_T$. At that rounding some row $v_T$ satisfies
$$
 v_T\cdot q_T=-\gamma_\infty+R\rho(d,N).
$$
Indeed the left maximum cannot be any smaller by the definition of $\gamma_N$, nor any larger by (2). That row must be tight at $w$ and must attain the full variation bound. Since $q_T-w$ is strictly positive on $T$ and strictly negative on its complement, the row must be at its maximum on $T$ and its minimum elsewhere. Consequently the matrix contains all the rows
$$
 \boxed{v_T=R\mathbf1_T-\big(Rw(T)+\gamma_\infty\big)\mathbf1,
 \quad |T|=t,\qquad w(T)=\sum_{j\in T}w_j.} \tag{3}
$$
They are distinct. This proves the stated necessity since $\binom dt=\binom dk$. It also gives uniqueness of $w$. Any other optimizer $u$ would satisfy $u(T)\le w(T)$ for every $t$-set. Summing gives equality throughout, and swapping individual indices gives $u=w$.

## 2. A construction achieving equality

Take **any** $1\le k\le\min(d-1,N)$, set $\delta=k(d-k)/(dN)$ and define
$$
 w=\frac{N-k}{N}e_1+\frac{k}{dN}\mathbf1.
$$
Use one rival for every $k$-set $T\subseteq[d]$. Give the root zero and give rival $T$ the row
$$
 v_T=\mathbf1_T-(w(T)+\gamma)\mathbf1.
$$
Every row has range one. At $w$ the root margin is $\gamma$, and no frequency improves it. Indeed the sum over $T$ of $q(T)-w(T)$ vanishes for every $q$. Thus $\gamma_\infty=\gamma$.

For a word of length at most $N$, let $s$ count the positive coordinates of its frequency $q$ outside the first coordinate.

* If $s\ge k$, take $k$ of these coordinates. Then $q(T)\ge k/N$ and $q(T)-w(T)\ge\delta$.
* If $s\le k-1$, some $k$-set containing the first coordinate covers the support of $q$. Then $q(T)-w(T)=1-w(T)=\delta$.

Conversely, at each of the frequencies
$$
 q_T=\frac{(N-k)e_1+\mathbf1_T}{N}
$$
the largest excess is $\delta$, attained only by $T$. Every other $k$-set has excess at most $\delta-1/N$. Hence $\gamma_N=\gamma-\delta$. Choosing $k$ as in Section 1 proves sharpness of (1) and, by the variation inequality, of the covering radius for the union of all grids.

## 3. Exactly one temporary rule

Choose
$$
 0<\epsilon<\frac1{N(N+1)},\qquad \gamma=\delta-\epsilon.
$$
The rival scores on a frequency $q$ become
$$
 v_T\cdot q=
 \begin{cases}
 q(T)-1+\epsilon & 1\in T,\\
 q(T)-k/N+\epsilon & 1\notin T.
 \end{cases} \tag{4}
$$
Let $Y$ be the set of all $b=\binom dk$ rivals. On the $b+1$ labels, **the only nontrivial implication is $Y\to z$** exactly on this interval of cumulative budgets $M$,
$$
 \boxed{\left\lfloor\frac{(k-1)N}{k}\right\rfloor+1
           \le M\le N.} \tag{5}
$$
At $N+1$ the closure becomes the identity forever. We may take rational $\epsilon$, translate each column and clear denominators for a nonnegative integer realization. The range and margins above refer to (4) before this rescaling.

**Proof.** At any $M$ in (5) one has $M\ge k$. For a chosen $T$ use
$$
 q_{T,M}=\frac{(M-k)e_1+\mathbf1_T}{M}.
$$
The label $T$ scores at least $\epsilon$. Every other set containing $1$ misses at least one slot, so its score is negative. Every other set omitting $1$ has mass at most $(k-1)/M<k/N-\epsilon$. Here the strict gap between the two fractions is at least $1/(MN)$. Thus $T$ beats every other label, while $z$ beats every rival except $T$. The root cannot beat all rivals by Section 2. This proves both that every leaf is free and that the full set of leaves is the unique minimal premise at the root.

For $k\ge2$ and an earlier budget $M$, fix $T$ containing $1$. To beat all rivals except $T$ the root needs at least $k-1$ positive coordinates outside $1$. Otherwise at least two $k$-sets containing $1$ cover the support. Some $k$-set omitting $1$ then has mass at least $(k-1)/M\ge k/N$, blocking a win. Thus the premise is not minimal earlier. For $k=1$ there is no earlier positive budget.

At $N+1$ choose a $k$-set $T$ omitting $1$ and use $q_{T,N+1}$. Each set containing $1$ misses at least one slot and each set omitting $1$ has mass at most $k/(N+1)$. All scores are strictly negative. Together with the previous leaf wins this proves the identity claim. ∎

**Cost of a mistaken extrapolation.** The temporary closure in (5) is a convex geometry. Its avoidance complex at $z$ is the boundary of a simplex on $b$ vertices. By [the sharp one-root bound](DUALITY.md#3-a-sharp-obstruction-with-only-one-possible-dependent-point) its permanent probe count is exactly $b$, whereas the identity has permanent probe count two. Taking $k=\lfloor d/2\rfloor$ and $N\ge k$ gives
$$
 p_\infty(C_N)=\binom d{\lfloor d/2\rfloor}\ge\frac{2^d}{d+1},
 \qquad p_\infty(C_{N+1})=2.
$$
For example, six probes and $N=300$ give exactly one 20-premise rule from budgets 201 through 300. The label it generates wins against all 20 rivals at budget 301. The construction calibrates its scores to $N$. This is a result about the **arity of one implication**. The [three-probe example](PLATEAU-THREE.md) gives unbounded permanent probe cost with a fixed number of probes and short premises.

## 4. What a finite prefix certifies

For any nonempty family of $m$ rivals put $s=\min(d,m)$. The right side of (1) can be replaced by $R\rho(s,N)$. Indeed an optimizer $w$ can be chosen with support of size at most $s$. Take a vertex of the optimal face of the linear program maximizing $u$ subject to $w\in P_d$ and $Vw+u\mathbf1\le0$. This face is nonempty and bounded. If $w$ has $l$ positive entries then the $d-l$ zero coordinates and the normalization leave $l$ more independent equalities needed for a vertex. There are only $m$ rival inequalities. Round within the selected support and use (2), noting that $\rho(l,N)$ increases weakly in $l$ by the nested simplices or the formula.

This has three consequences.

* **A witness from a promised gap.** If the best margin is greater than $R\rho(s,N)$, some word of length at most $N$ works. In particular $N>Rs/(4\gamma_\infty)$ is sufficient when $\gamma_\infty>0$.
* **A certificate of permanent hiding.** If $\gamma_N\le-R\rho(s,N)$ then $\gamma_\infty\le0$. If this holds for all hidden candidates outside all nonempty input families at budget $N$, the closure has stabilized. The sufficient condition can miss genuine ties.
* **One approximate mixture.** A candidate hidden at budget $N$ has a probability $p$ on its rivals with
$$
 s_j(z)\le\sum_i p_i s_j(i)+R\rho(s,N)\quad\text{for every primitive }j.
$$
Indeed the smallest signed additive allowance equals $\gamma_\infty$. To see this, apply convex separation to the downward hull of the rival profiles. The point $s(z)-a\mathbf1$ lies in that hull exactly when $g(w)\le a$ for every frequency $w$. Use (1). The allowance for prefix hiding is sharp with unrestricted rivals by Section 2 with $\gamma=\delta$. If strict blocking at the prefix is required, Section 3 approaches the same constant.

A different estimate is helpful with many probes. The sampling argument in [Lipton and Young, Section 3](https://www.cs.ucr.edu/~neal/publication/Lipton94Simple.pdf#page=3) gives
$$
 \gamma_\infty-\gamma_N\le R\sqrt{\frac{\log m}{2N}}.
$$
Draw $N$ probes independently from $w$. On each row, Hoeffding's inequality bounds the probability of an upward deviation of at least $a>0$ by $\exp(-2Na^2/R^2)$ for $R>0$. A union bound over the $m$ rows and passage to the threshold give the estimate. Thus one may take the smaller of the two errors. The support bound is particularly useful when the budget is large.

## 5. Which topological features can survive a positive margin?

For real $\tau$, let $K_N(\tau)$ consist of the sets of rivals that the root can simultaneously beat with per-copy margin **strictly greater than** $\tau$ at cost at most $N$. Include the empty face. Write $K_\infty(\tau)$ for the limit and $e=R\rho(d,N)$. Equation (1) applied to every row subset gives the natural inclusions
$$
 K_N(\tau)\ \subseteq\ K_\infty(\tau)\
 \subseteq\ K_N(\tau-e).
$$
Consequently on any induced subcomplex the map of reduced homology from the first to the last has rank in degree $j\ge0$ bounded by
$$
 \boxed{\displaystyle {d-1\choose j+1}.}
$$
It factors through the middle complex, and the [transpose theorem](DUALITY.md) bounds the middle Betti numbers after shifting every row by $\tau\mathbf1$. This works over any coefficient field. In particular homology in degrees $j\ge d-1$ cannot persist over this entire margin interval, however large the observed Betti numbers at one threshold. The cutoff in (1) is sharp for containment of faces. This does not assert sharpness for each homology rank.

There is a direct interpretation without homology. Suppose a family $Y$ of more than $d$ rivals is a minimal premise at the root at budget $N$. It cannot remain a premise at all budgets. Otherwise in the continuous simplex the convex sets where the root beats each rival would have empty total intersection but every proper intersection nonempty. This violates [Helly's theorem](https://www.comm.utoronto.ca/~frank/notes/caratheodory.pdf#page=4) in dimension $d-1$. Thus both the impending disappearance and an upper bound on its eventual winning margin follow from current observations.

The number of rivals forced by equality in (1) is a **minimum for maximal margin loss**. It need not be the maximum size of a minimal premise when the margin can be arbitrarily small.

The [score-level calculation](DEEP-MARGIN-LEVELS.md) determines how many distinct values within each probe suffice for equality. The [integer score constructions](INTEGER-TABLES.md) instead control the range for large implications that disappear in one step. They do not impose maximal margin loss.
