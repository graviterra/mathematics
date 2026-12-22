# What equality in the parity bound means

**Graviterra** · Independent composition

[Guide](CONVEXITY.md) · [Realizing equality](CEILING.md) · [Parity upper bounds](NEAR-PARITY.md) · [Affine slices](PROJECTIONS.md)

The equality case has a description in the original lattice of **counts**. It also yields a constraint on **every future winning word**.

Throughout, $d\ge2$, $c(x)=\sum_j x_j$, and $m=2^d-2$. A gain is the linear score of the root minus the score of a rival. A strict win means that every gain is positive. A minimal premise at budget $N$ blocks all such wins on nonempty words through $N$ and admits one when any single rival is removed.

## 1. A geometric equivalence

Consider sets of $2^d$ distinct nonnegative integer vectors
$$
 D=\{0\}\cup V\cup\{q\},\qquad |V|=m,\qquad
 1\le c(v)\le N<T=c(q)\quad(v\in V).
$$
Call $V$ the contacts. Impose two geometric conditions.

* $\operatorname{conv}D\cap\mathbb Z^d=D$, and each parity class modulo two occurs once.
* Each $v\in V$ lies outside the cone on the other vectors of $D$. Equivalently, after normalization by $c$, each $v/c(v)$ is extreme and differs from all other normalized points.

**Theorem.** At any fixed $N$,
$$
\begin{aligned}
 H(d,N)=m
 &\iff \text{such a set exists with some }T>N,\\
 J(d,N)=m
 &\iff \text{such a set exists with }T=N+1 .
\end{aligned} \tag{1}
$$
For the second equivalence it suffices that some minimal premise of size $m$ admit a strict win at $N+1$, with no further hypothesis on the closure. A realization of either condition can use nonnegative integer scores. It has just the rule “all rivals imply the root” from the largest contact cost to $T-1$, then the identity at $T$. This is an existence assertion about a realization. In the first line $T$ can depend on the reduced contacts. It need not coincide with the first win of the original scores.

In polytope language the set is the vertex set of an empty lattice polytope with the origin adjacent to all other vertices except $q$. The origin and $q$ have the unique minimum and maximum costs. Adjacency to the contacts follows by intersecting the cone at zero with a positive cost section. We will prove that $q$ is in the interior of the cone on $V$. Thus it cannot be adjacent to zero.

## 2. The descent

In this step the coordinates may be signed. Replace $c$ by any linear form satisfying $0<c(v)<c(q)$ on the contacts. Keep both geometric conditions. For every $x\in\mathbb Z^d$ there is a unique $p(x)\in D$ with the same parity. Iterate
$$
 x_0=x,\qquad x_{j+1}=\tfrac12(x_j+p(x_j)).
$$
All points are integral. Their distances to $K=\operatorname{conv}D$ at least halve at each step, since averaging a closest point with $p(x_j)$ stays in $K$. The orbit is bounded and has only finitely many lattice points, so it reaches $K$. By emptiness, it reaches $D$ and stays there.

Suppose $h_v$ are linear forms with $h_v(v)=0$ and $h_v>0$ at all other nonzero members of $D$. Such forms exist by exposing a vertex of the normalized section. If every $h_v(x)>0$, all subsequent points retain this property, so the terminal point is forced to be $q$. Reversing $s$ steps gives
$$
 \boxed{x=q+\sum_{j=0}^{s-1}2^j(q-p(x_j)).} \tag{2}
$$
In particular **every linear functional uniquely maximized at $q$ on $D$ is uniquely minimized at $q$ on the strict integral solutions**. Formula (2) is a necessary condition. It does not declare every such sum a win.

Two consequences will be useful.

* Every nonzero integral solution of all weak comparisons $h_v\ge0$ either satisfies (2), or is a positive integer multiple of one contact. Indeed a terminal contact $v$ forces $h_v$ to have been zero throughout, and all earlier representatives were $0$ or $v$. Equation (2) with $v$ in place of $q$ gives a positive integer multiple. A terminal zero requires the orbit to have been identically zero since every other representative is positive for some $h_v$. Here $m\ge2$.
* Applying (2) to $x=\sum_{v\in V}v$, which satisfies all comparisons strictly, puts $q$ in the interior of the cone on $V$. Move the terms $2^j q$ with $p(x_j)\ne q$ to the left to get a positive combination of **all** the contacts. The points in $D$ span $\mathbb R^d$ since their reductions span modulo two. Therefore $V$ has full rank and the positive combination is interior.

## 3. From geometry to scores

For each contact $v$ choose a homogeneous linear gain $g_v$ strictly negative there and strictly positive at every other nonzero member of $D$. Strict separation in the normalized section gives this, and rational approximation followed by clearing denominators gives integer coefficients. Put
$$
 h_v=g_v-\frac{g_v(v)}{c(v)}c .
$$
These are exposing forms as in Section 2. On any $x$ of positive cost satisfying all the $g_v\ge0$, every $h_v$ is strictly positive. Hence (2) applies. The only such $x$ through cost $T$ is $q$, where the original gains are strictly positive.

At contact $v$ the corresponding rival beats the root, which beats every other rival. Thus all rivals are individually indispensable, and on deleting any one rival the root is exposed at that contact. Up to the first win the only nontrivial implication, once all contacts are affordable, uses all rivals and has the root as conclusion. At $T$ every label is exposed. Taking the root score in each column to be the largest of zero and all gain entries in that column, then subtracting each gain from it, gives nonnegative integer scores.

This argument permits **any** gains with the indicated private signs. The same set $D$ works for any admissible positive costs, or after any unimodular change of lattice coordinates which makes all displayed vectors nonnegative and orders the costs as required.


## 4. From scores to geometry

Apply [finite threshold relaxation](FINITE-HELLY.md#1-reduction-to-empty-polytopes) to a minimal premise of size $m$ through $N$. We get linear forms $h_i$ and primitive affordable contacts $v_i$ with
$$
 h_i(v_i)=0,\qquad h_j(v_i)>0\quad(j\ne i).
$$
The relaxed comparisons still have no old strict win. Every original strict win at any positive cost remains strict for the relaxed system, since each relaxation adds a nonnegative multiple of $c$. Two contacts cannot have the same parity, since their average would give a strict old win. None has zero parity.

There exists a nonnegative integral strict win of the relaxed system. For instance the sum of two different contacts works. Take one of least cost $T$ and call it $q$. We have $T>N$. If an original strict win occurs at $N+1$, take it for $q$. Halving $q$ or averaging it with a contact rules out zero parity and every contact parity, respectively. The strictness of the relaxed comparisons persists in each of these operations. Thus $\{0,V,q\}$ represents all parities.

The form $h_i$ excludes $v_i$ from the cone of the others. If a nonzero lattice point of the hull belongs to a zero face of $h_i$, it lies on $[0,v_i]$ and must equal $v_i$ by primitivity. Otherwise it satisfies all comparisons strictly, hence has cost at least $T$. Only $q$ does in the hull. This proves both geometric conditions and completes (1). ∎

## 5. Consequences for the original observations

**Every future strict win has the same arithmetic constraint.** When a premise of size $m$ eventually admits a strict win, apply Section 4 at the last budget before that win. Minimality persists up to that budget, since each deletion already has a witness. Now $q$ is the original first winning count vector. All original wins satisfy (2). In particular $q$ is unique. In the [explicit construction](CEILING.md) every coordinate of every member of $D$ is at most the corresponding coordinate of $q$. Thus **every winning word must contain at least the counts in $q$**, in every coordinate. This inclusion is necessary, and adding letters to a winning word need not preserve a strict comparison.

**Ties matter for the generator.** Restrict the original catalogue to the root and the $m$ rivals $Y$. On an old witness for deleting rival $i$, the root beats the other rivals and $i$ at least ties the root. Consequently each rival beats all the other rivals there. The set $Y$ is a minimal generator of the catalogue. It is the least generator exactly when every rival also beats the root and all other rivals strictly somewhere. If a rival $i$ has no such word, the whole catalogue minus $i$ is another generator. Anti-exchange fails over $Y\setminus\{i\}$ between $i$ and the root. In contrast, the strict private signs in Section 3 ensure least generation throughout the stated interval.

**Several simultaneous first wins.** More generally partition a complete set of parity representatives into $\{0\},V,W$ with $V,W$ nonempty, contacts strictly cheaper than $T$ and all of $W$ of cost $T$. Assume the hull has only these lattice points, and each contact lies outside the cone on all the others. Apply Section 3 with gains positive on all of $W$. Every positive-cost weak win for these gains reaches some $w\in W$ under descent. Formula (2) now holds with that $w$ in place of $q$. Therefore cost is at least $T$. At equality all representatives used have cost $T$, but the formula alone need not imply the initial point equals $w$. To identify the whole first layer, one must check for extra wins in the affine span of $W$. The [rank bound](NEAR-PARITY.md) forces all first wins into that span whenever $W$ is linearly independent.
