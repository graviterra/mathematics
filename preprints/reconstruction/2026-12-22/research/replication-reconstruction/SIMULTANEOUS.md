# Simultaneous numerical certificates and the exact effect of ties

**Graviterra** · Independent composition

[Research guide](CONVEXITY.md) · [Constructing the panel](MEASUREMENTS.md) · [Facet counts](FACET-COUNTS.md) · [Short certificates](CERTIFICATES.md)

Assume $d\ge2$. Fix a finite irredundant basis $A=\{a_1,\dots,a_k\}\subset\mathbb R^d$. Words are nonzero nonnegative integer vectors and a word $p$ reports $H(p)=\max_i p\cdot a_i$. We count panel entries with unrestricted word length. Directions can be chosen using $A$.

Two different tasks are relevant.

* $C(A)$ is the fewest measurements forcing every $a_i$ to occur in **every** matching finite list. The matching list may also contain other indispensable profiles.
* $M(A)$ is the fewest measurements identifying $A$ among matching lists of size at most $k$.

The first task allows additional members. Excluding them as well for capacity $k+1$ or larger requires all the facet rays, as in [MEASUREMENTS](MEASUREMENTS.md).

## 1. Exact formulas for every basis

A tie word has at least two maximizers in $A$. For a finite set $U$ of tie words, put
$$
 r_i(U)=\operatorname{rank}\{p\in U:p\cdot a_i=H(p)\},\qquad
 t(U)=\#\{i:r_i(U)>0\}.
$$
Allow $U=\varnothing$. Then
$$
 \boxed{\begin{aligned}
 C(A)&=k(d+1)+\min_U\Big(|U|-\sum_i r_i(U)\Big),\\
 M(A)&=kd+\min_U\Big(|U|+t(U)-\sum_i r_i(U)\Big).
 \end{aligned}} \tag{1}
$$
Thus the exact price of an unrestricted forcing certificate relative to minimum-size determination depends on how many profiles profit from a panel of ties. For instance when $k=2$ and the measurable tie space has rank $r$, these formulas give $2d+2-r$ and $\min(2d,2d-r+2)$ respectively.

**Forcing lower bound.** Consider any successful panel $E$ and take $U$ to be its ties. For every $i$ some measured word $c_i$ must have $a_i$ as the sole point of its exposed face in $P_E=\{x:p\cdot x\le H(p),\ p\in E\}$. Otherwise choose a different maximizer in each face to form a matching list omitting $a_i$. Each $c_i$ is a strict win in $A$.

Even after removing all the $c_i$, the words active at each $a_i$ must retain rank $d$. Indeed, project these remaining active words to $c_i^\perp$. They positively span this space, since otherwise a nonzero direction perpendicular to $c_i$ and nonpositive on all the active words would preserve the exposed face for small displacements. The other $c_j$ are slack at $a_i$. A nonnegative dependence among the projected words lifts to a positive multiple of $c_i$, since all measured directions are nonzero and nonnegative. Such a nontrivial dependence exists by positive spanning in dimension $d-1\ge1$. The remaining active words thus span all of $\mathbb R^d$. Besides $c_i$, at least $d-r_i(U)$ strict wins per vertex are needed.

**Forcing upper bound.** Fix $U$. For each $i$, extend a basis of its active ties to a basis of $\mathbb R^d$ by $d-r_i(U)$ words won strictly by $a_i$. This is possible since the cone of strict positive wins has nonempty interior. Add one word equal to the sum of this basis. Every competitor attaining the sum must attain all $d$ individual upper bounds, hence must be $a_i$. This gives the first formula.

**Capacity lower bound.** For every $i$ the tight words must have rank $d$, since otherwise a small perpendicular perturbation of $a_i$ preserves all panel maxima while changing the basis. If $r_i=0$, this needs $d$ strict wins. If $r_i>0$ and only $d-r_i$ strict wins are available, their span and the active tie span are complementary. Choose a displacement whose pairing is zero on the strict span and $-\sum_j p_j$ on the tie span. This is a consistent linear prescription on complementary spaces. Small positive motion keeps every strict win and strict loss, and leaves the formerly tied maxima to the untouched profiles. This contradicts determination. Thus a touched profile needs at least $d-r_i+1$ strict wins. Summing proves the lower bound on $M$.

**Capacity upper bound.** For a given $U$, first force each of the $t(U)$ touched profiles by the forcing construction. The other $k-t(U)$ use $d$ strict words each, via the [triangular construction](MEASUREMENTS.md#1-the-triangular-construction-with-no-spare-profile). Choose their word groups in open cones of strict wins against the **whole** basis $A$. The triangular construction allows this, since it only takes sufficiently small rational perturbations of freely chosen strict wins. Each forced profile therefore loses on every residual word. The residual groups must be matched by the remaining at most $k-t(U)$ slots, which the triangular argument determines uniquely. This proves (1). ∎

**Equivalent geometry.** Let $\rho_A(S)$ be the least number of inequalities $p\cdot x\le H(p)$ needed to make each member of $S\subseteq A$ a vertex of their intersection. For $S=\varnothing$ put $\rho_A(S)=0$. By rank and strict completion,
$$
 \rho_A(S)=\min_U\left(|U|+\sum_{a_i\in S}(d-r_i(U))\right).
$$
Consequently
$$
 C(A)=k+\rho_A(A),\qquad
 M(A)=\min_{S\subseteq A}\left((k-|S|)d+|S|+\rho_A(S)\right). \tag{2}
$$
In the second equality minimize over $S$ for fixed $U$. Include every $i$ with $r_i>1$, omit those with $r_i=0$, and choose freely at $r_i=1$.

The first formula in (1) also gives the optimum for forcing just a prescribed subset $S$, by restricting the sum to its members and replacing $k$ by $|S|$. Ties with members outside $S$ are harmless.

## 2. Why the tie optimization is finite

For every $I\subseteq[k]$ with $|I|\ge2$, let $D_I$ consist of measurable words with **exactly** that set of maximizing profiles, and $W_I=\operatorname{span}D_I$. One may restrict to a single finite pool consisting of $\dim W_I$ suitably chosen words of each type. Thus (1) reduces to a finite rank optimization once the actual measurable tie spaces and representatives are available.

Indeed, any selection can first be thinned within each type to at most $\dim W_I$ words spanning the same space. To choose the finite pool, take $\dim W_I$ formal slots varying over $W_I$ for each nonempty type. For every subset of slots and every profile, request that the corresponding active rank be as large as possible over those spaces. Each request can be enforced by a nonzero maximal minor polynomial (rank zero needs no condition). The product of these finitely many nonzero polynomials is nonzero.

For each type choose a basis in $D_I$. Positive integer combinations of the basis stay in $D_I$, because the equalities and the strict inequalities are preserved under addition. A nonzero polynomial cannot vanish identically on the resulting product of positive integer grids in basis coordinates, by induction on the number of variables. Choose a point off its zero set. This gives one finite pool attaining every requested rank simultaneously. Replacing any thinned selection with the corresponding slots cannot increase either objective in (1). This argument assumes no rationality of $A$ and does not claim that exact detection of rational relations is possible from approximate real input.

## 3. Sharp best and worst counts across bases

For $p\ge d+1$ let $F_d(p)$ denote the number of facets of the cyclic $d$-polytope with $p$ vertices. Explicitly, for $j\ge1$,
$$
 F_{2j}(p)=\frac p{p-j}\binom{p-j}{j},\qquad
 F_{2j+1}(p)=2\binom{p-j-1}{j}.
$$
These are the extremal counts by [McMullen's upper bound theorem](https://www.cambridge.org/core/journals/mathematika/article/maximum-numbers-of-faces-of-a-convex-polytope/13483049ECEDF0F2D760C50BAE8D6F21). See also the [formula in Theorem 1.1](https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Preprintfiles/051a-PREPRINT.pdf#page=2). Put
$$
 p_d(1)=d,\qquad p_d(k)=\min\{p\ge d+1:F_d(p)\ge k+1\}\quad(k\ge2).
$$
Over all irredundant $k$-point bases in dimension $d$,
$$
 \boxed{\begin{array}{c|cc}
 &\text{least possible}&\text{greatest possible}\\ \hline
 C(A)&k+p_d(k)&k(d+1)\\
 M(A)&\min(kd,k+p_d(k))&kd .
 \end{array}} \tag{3}
$$
In particular the least simultaneous forcing count in dimension two is $2k+1$. At capacity $k$ every planar basis needs exactly $2k$ entries. For $k\ge2$ and $d\ge3$ both minima are $k+p_d(k)$. For fixed $d\ge4$ this is $k+\Theta_d(k^{1/\lfloor d/2\rfloor})$.

**Vertex bound.** An intersection of $p$ nonzero nonnegative word inequalities with at least two vertices has at most $F_d(p)-1$ vertices. Translate a strictly feasible point to zero and scale the inequalities to $u_j\cdot x\le1$. The $u_j$ are still nonzero and nonnegative. A vertex selects an exposed face of $Q=\operatorname{conv}\{u_j\}$ containing $d$ linearly independent active normals, thus of affine dimension $d-1$. If $\dim Q=d-1$, the entire $Q$ would be selected, giving at most one vertex. Lower dimension cannot give a vertex. Hence $Q$ has dimension $d$. Every vertex selects a distinct facet of $Q$, and its supporting halfspace contains zero strictly. Since $0\notin Q$, at least one facet excludes zero and is unavailable. The upper bound theorem gives the claim. One vertex always needs at least $d$ inequalities.

**Attainment.** Start with a rational cyclic polytope $Q$ on $p$ vertices and translate an exterior rational point just beyond the relative interior of one facet to zero. Exactly that one facet excludes zero, and zero lies strictly inside all other facet halfspaces. Since zero is outside $Q$, a rational linear form is strictly positive on all of $Q$. Take $d$ independent rational forms sufficiently close to it and use them as an invertible linear change of variables. All vertices $u_j$ of the transformed polytope now have strictly positive coordinates.

In $\{x:u_j\cdot x\le1\}$ each of the $F_d(p)-1$ remaining facets gives a distinct vertex by scaling its supporting equation to right hand side one. Its active normals have rank $d$. Select any $k$ such vertices as $A$, clearing denominators on the $u_j$ to make integer words. Replacing each right hand side by its actual observed maximum on the selected vertices retains every tight equation at them. Each selected point remains a vertex and is strictly exposed by the sum of $d$ independent active words, so $A$ is irredundant. This proves attainability of $\rho_A(A)=p_d(k)$ for $k\ge2$. The singleton case follows from coordinate words.

**Finishing (3).** Formula (2) gives the least $C$. For nonempty $S$ of size $t$, $\rho_A(S)\ge p_d(t)$. Since $p_d(t+1)\le p_d(t)+1$, the lower bound $(k-t)d+t+p_d(t)$ is nonincreasing in $t\ge1$. The empty choice costs $kd$. Applying (2) to the attaining configuration gives equality for the least $M$. The worst counts follow from (1) with $U=\varnothing$, attained by bases with no measurable ties as in [MEASUREMENTS](MEASUREMENTS.md). ∎
