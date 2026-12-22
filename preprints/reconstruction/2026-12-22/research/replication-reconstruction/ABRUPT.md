# How large a rule can disappear in the very next copy?

**Graviterra** · Independent composition

[Uniform size theorem](FINITE-UNIFORM.md) · [Central window](FINITE-THRESHOLD.md) · [Exact small budgets](FINITE-HELLY.md) · [Winning margins](MARGINS.md)

There is a strengthening of the temporary-premise theorem. The long and short timescales can be separated by just **one additional copy**.

Use $d\ge2$ real additive probes and all nonempty words through budget $N\ge1$. On $m$ leaves $Y$ and a root $z$, require
$$
 C_N(A)=
 \begin{cases}
   Y\cup\{z\}& A=Y,\\
   A & A\ne Y,
 \end{cases}
 \qquad
 C_{N+1}(A)=A\quad\text{for every }A.
$$
Thus the only nontrivial implication at $N$ needs all $m$ premises, and nothing remains hidden at $N+1$. Let $J(d,N)$ denote the largest possible $m$. Write $H(d,N)$ for the unrestricted maximum minimal premise size at budget $N$ and $P(d,N)=\sum_{j=1}^{\min(N,d)}\binom dj$.

**Theorem.** The abrupt change costs nothing in the range $N<d$ and asymptotically nothing at any budget.
$$
 \boxed{\begin{aligned}
 J(d,N)&= H(d,N) &&(1\le N<d),\\
 2^d-2^{\lfloor d/2\rfloor}-2^{\lceil d/2\rceil-1}+1
 &\le J(d,N)\le H(d,N)\le 2^d-1 &&(N\ge d),\\
 \inf_{N\ge1} J(d,N)/P(d,N)&\longrightarrow1 &&(d\to\infty).
 \end{aligned}} \tag{1}
$$
One may use nonnegative integer scores and strict comparisons at the decisive words. In particular the same Gaussian transition and relative asymptotics as for $H$ hold, including the linear regime below half the dimension. In fact [the fixed-dimension theorem](FINITE-STABILIZATION.md) gives exact equality $J=H$ for every sufficiently large budget at each fixed dimension, and for every budget with two or three probes. The intermediate range in general is open here. For $d\ge4$ and $N\ge9d+20$, the [complete parity construction](CEILING.md) gives the exact value $2^d-2$. The [full rank result](FRONTIER.md) shows how many rivals have to be given up to allow independent first wins.

## 1. Allowing a specified winning word

Write $S$ for the finite set of frequencies of cost at most $N$. A set $V\subseteq S$ of contact points and a new frequency $q$ of cost $N+1$ suffice if
$$
 \operatorname{conv}(V\cup\{q\})\cap S=V,\qquad
 v\notin\operatorname{conv}((V\setminus\{v\})\cup\{q\})
 \quad(v\in V). \tag{2}
$$
They give $J(d,N)\ge |V|$. The same assertion holds if $q$ is replaced by a finite collection of new frequencies, with all of them winning.

For each $v$ take the convex hull on the right of (2). Their intersection misses $S$. On the finite set $S$ each hull is specified by finitely many strict affine inequalities, by strictly separating each excluded point from the compact hull. These inequalities hold throughout the hull, in particular at $q$. Take a minimal subsystem still infeasible on $S$. At least one inequality from each hull survives since $v$ belongs to all the other hulls.

Take these inequalities, in the form $g_i(w)>0$, as the root's gains against the leaves. Every affine function on the frequency simplex is the average of its vertex values with weights $w$, so these are legitimate scores. Each omitted row has a word of cost at most $N$ strictly satisfying every other row. The omitted row fails there. Subtract a common small positive constant from all gains, preserving the finitely many desired strict wins, including the wins at $q$. Now the omitted leaf strictly beats the root and all other leaves at its witness. The full system still fails at every old frequency, with a strict blocker. Thus at budget $N$ the only nontrivial implication uses all surviving leaves, and at $N+1$ every label wins against all others. All the strict inequalities persist under a sufficiently small rational perturbation. Clear denominators and translate columns. This proves the criterion.

## 2. Fewer slots than probes

By [the discrete Helly characterization](FINITE-HELLY.md#1-reduction-to-empty-polytopes) there is a set $V$ of size $H(d,N)$ in convex position with $\operatorname{conv}(V)\cap S=V$. Take $q$ uniform on **any** $N+1$ different probes. A convex combination using it with positive weight has at least $N+1$ positive coordinates. Such a combination cannot belong to $S$. Thus (2) holds. In fact we may use all these uniform frequencies simultaneously, since no combination involving any of them can be old.

This proves $J=H$ in the entire range $N<d$. It also shows that the root can win strictly on **every word of length $N+1$ with distinct letters** at the first budget where it wins against the full set.

## 3. At least as many slots as probes

Use [the asymmetric cube](FINITE-THRESHOLD.md#1-a-family-of-empty-polytopes) with $r=\lceil d/2\rceil$. Put $b=d-2r+1\in\{0,1\}$, $k=N-2r+2$, $t=d-r\ge1$, and $K=(k,1,\ldots,1)$ of length $r$. The selected vectors use $a_i\in\{K_i,K_i+1\}$ and binary $x$ of length $t$. The physical length is $\sum_i a_i$. Except for the specified restriction when $x=0$, the only excluded corner of the $a$ coordinates is the one with all $a_i=K_i+1$.

Add back this corner with **any nonzero** binary $x$. Its physical counts are nonnegative, since $b\le1$, and the length is $N+1$. We can include every such choice at once, giving $2^t-1$ distinct new frequencies.

To verify (2), express a physical word of cost at most $N$ whose frequency is in the enlarged hull as a nonzero nonnegative linear combination of the chosen count vectors. Use the integral inverse change of coordinates in the cube construction. If a new vector occurs with positive coefficient, some resulting $x_s$ is positive, hence at least one. All vectors, old and new, obey $a_i\ge K_i x_s$. The resulting vector therefore satisfies $a_i\ge K_i$ everywhere. Not all can be strictly larger since $\sum_i(K_i+1)=N+1$. At equality in one index $i$, we must have $x_s=1$ and $a_i=K_i x_s$. No new vector attains that equality, a contradiction. Only old vectors remain, and their original proof gives (2).

The count of old points is the lower bound in (1). The upper bounds follow from the definition and the [verified parity bound](lean/README.md). Combine these estimates for $N\ge d$ with the equality for $N<d$ and [uniform relative convergence](FINITE-UNIFORM.md) to conclude. ∎

## 4. What changes for reconstruction?

At budget $N$, the full catalogue and the leaves alone have the same observation. Their unique least generator is the set of leaves. At $N+1$, the full catalogue can only be generated by itself. These two closures are both convex geometries.

For $m\ge2$, the first closure, considered as a permanent geometry, needs [exactly $m$ primitive probes](DUALITY.md#3-a-sharp-obstruction-with-only-one-possible-dependent-point). The second needs two. Thus under (1) the permanent probe count can fall from nearly $2^d$ to two in a single step even though the actual experiment continues to use the same $d$ probes.

This is an extremal existence theorem. Detecting the change with an externally specified lower bound on the winning margin is an additional constraint, studied in [the range bound](MARGINS.md).

## 5. Rates, ties and integer scores

Both uniform error estimates in [the adaptive construction](FINITE-ADAPTIVE.md) also hold for $J$. Below $d$ use $J=H$ and from $d$ onward the error is exponentially small.

The construction can have a convex geometry at **every** prefix. Keep one strict blocker at every old frequency and the designated strict wins through $N+1$. These finitely many strict conditions give an open region. Choose rational scores there avoiding every hyperplane on which two labels tie at any nonempty word through $N+1$. Whenever every test orders the labels strictly, anti-exchange holds. Two distinct labels substituting for one another over a family would have to tie on any word exposing either one above that family. After $N+1$ the closure remains the identity. Clearing denominators gives integer scores, with no prescribed upper bound.

Separately, the [direct integer construction](INTEGER-TABLES.md) gives the same uniform equivalence with scores in $[0,21(N+2)]$. It ensures strict comparisons at the required witnesses and a blocker on every old word. The bounded construction can have ties at other comparisons.
