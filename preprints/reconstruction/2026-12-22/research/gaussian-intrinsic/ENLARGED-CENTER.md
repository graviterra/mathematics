# The commutant of the old maps and the center after scalar extension

**Graviterra · Gaussian flags and reconstruction · Written theorem**

Let $A$ be the old Gaussian graph algebra with constant coefficient field $B$ and chamber $(X,\mu)$. Use a right amenable division ring $K$ over central $B$ as in [SCALAR-MODULES](SCALAR-MODULES.md), with a ranked reference realization. Let $D_0$ be the finite terms over the completed old labels and the named $K$-graphs, $D_1$ their rank completion, and $C$ the graph algebra of $D_1$. Write $V$ for the unary space. For arbitrary $K$ the notation $L^0(X;K)$ here means **countable measurable pastings of constants**, modulo null sets. Equivalently these are the strongly measurable functions for the discrete rank metric of $K$.

Then
$$
 \boxed{\qquad
     C\cap A'=L^0(X;K),\qquad Z(C)=L^0(X;Z(K)).
 \qquad}                                                         \tag{1}
$$
The first commutant is taken inside $C$. In particular for the shear both rings are $L^0(X;B(t))$. More generally, the labels of $D_1$ invariant under the diagonal action of $A$ in any finite arity are precisely the countable measurable pastings of solution spaces of linear equations over $K$.

Only the **rank closure of the generated finite terms** is in question. A further enlargement with its own additional operators can have a larger commutant. The commutators with $A$ even give a sharp quantitative test for (1), proved in [COMMUTATOR](COMMUTATOR.md).

## 1. A rank bound with no ambient division ring hypothesis

Suppose $d_1,\ldots,d_m$ are distinguished operators in the enlargement, commuting with $A$. Suppose every nonzero $B$-linear combination of the list is injective. They need not generate a division ring. Put
$$
                    L=\{(d_1v,\ldots,d_mv):v\in V\}.
$$
For every old predicate $P$ of arity $m$,
$$
                           m\,r(P\cap L)\le r(P).                 \tag{2}
$$
This unary version of the independent-list estimate follows by the argument of [ALGEBRAIC §2](ALGEBRAIC.md). Indeed minimize $r(P)-m r(P\cap L)$ over old $P$. The function is continuous and submodular, so has a largest minimizer by the summable near-minimizer argument of [GAP §3](GAP.md). It is preserved by diagonal old units since they preserve $L$ and all ranks. Thus the largest minimizer is invariant under diagonal $A$, as every old element is a sum of units.

By the old invariant-label theorem in the cited argument, that minimizer is a countable measurable pasting of $B$-coefficient subspaces. On each proper piece a nonzero $B$-row kills it, so its intersection with $L$ is zero by injectivity. On each full piece the inequality holds with equality, since the parametrization of $L$ is injective. The pieces split $L$ by commutation with the old central projections. Summing gives (2). The same proof works on every positive old central restriction, with ranks normalized there.

## 2. The scalar test

Let $c\in C$ commute with $A$. For each $k\in K$ the kernel of $c-k$ is invariant under $A$, hence is an old central event by [NONAMBIENT §2](NONAMBIENT.md). These events are pairwise disjoint since nonzero differences of constants are invertible. Only countably many can be nonzero.

Suppose their union misses a positive event. Restrict to that event and normalize its measure to one. Every $c-k$ is now injective. If $w_1,\ldots,w_s$ are $B$-independent in $K$, the list
$$
                       w_1,\ldots,w_s,\ w_1 c,\ldots,w_s c
$$
satisfies the hypotheses of (2). Indeed a nonzero coefficient combination has the form $a+b c$ with $a,b\in K$ not both zero. For $b\ne0$ factor it as $b(c+b^{-1}a)$, and for $b=0$ use the unit $a$. There is no need for $c$ to commute with $K$.

Write $G$ for the graph of $c$. For any finite predicate $P\in(D_0)_2$, we claim
$$
                       2r(G\cap P)\le r(P).                       \tag{3}
$$
Present $P=F(\ker M)$ over $A\otimes_B K$ on $a_0$ inputs. Take $B$-spaces $W\subseteq W'$ of dimensions $s,s'$ with $s>0$, containing in $W'$ the needed right translates of $W$. Use the preceding list for a basis of $W$. By [coefficient transfer](NONAMBIENT.md) there is an old predicate $\widehat P$ of rank at most $s\,r(P)+a_0(s'-s)$ containing the lists
$$
                        (w_i v,w_i c v)_{i=1}^s
                          \qquad ((v,c v)\in G\cap P).
$$
The list parametrization is injective. Apply (2) after permuting coordinates to get
$$
                   2s\,r(G\cap P)\le r(\widehat P)
                         \le s\,r(P)+a_0(s'-s).
$$
Right amenability gives (3).

Consequently every finite predicate has rank distance at least $1$ from $G$, since $r(G)=1$. But the graph belongs to the rank closure of these predicates, a contradiction. Restriction to the event causes no loss of density, since old central restrictions preserve finite constructions and are rank continuous. This proves that the countably many equality events cover $X$, so $c$ is a measurable pasting of constants.

Conversely every such paste is in the rank completion, using finite partial pastes and assigning zero elsewhere. It commutes with $A$. The operator rank of the difference of two pastes is the measure of their disagreement set. This proves the first identity of (1).

In fact the graph of every element of this commutant belongs to the intersection closure $D_\cap$ of [HULLS](HULLS.md). For a paste of $k_i$ on old events $z_i$ it is the intersection of the finite conditions $z_i y=k_i z_i x$. Equality can be checked on every piece since the omitted tails have rank tending to zero. Thus the graph is fixed in all interpretations with the same finite tests on the same vectors.

## 3. The center and the invariant labels

To commute with every member of $K$ a pasting must take values in $Z(K)$ on each positive piece. For the converse note that an operator commuting with $A$ and $K$ preserves each finite predicate by inclusion, since it carries witnesses for the finite equations to witnesses. It therefore commutes with all finite graph operators. Those operators are dense in $C$ by [COMPLETION-MAP §1](COMPLETION-MAP.md), so it commutes with $C$. This proves the center formula even for an uncountable division ring.

For labels invariant under diagonal $A$ proceed by induction on arity. The unary case is [NONAMBIENT §2](NONAMBIENT.md). Project to all coordinates except the last. The image is invariant, and the vertical kernel is an old central event. By induction and ordinary elimination over the division ring, on countably many pieces the image has a parametrization by a subset of its coordinates via a matrix over $K$. Refine by the vertical event. Where the last coordinate is free take the product with the whole last space. Where the vertical kernel vanishes the last coordinate is a distinguished map of the free parameters. Since the parametrization commutes with $A$, invariance makes every entry of this map commute with $A$ on that piece. Extend by zero and apply the first identity of (1) to each entry. A further countable refinement gives the required $K$-coefficient description. Conversely such solution spaces and their pastes are labels invariant under $A$. Equivalently the coefficient subspaces in column notation are right $K$-subspaces of $K^n$.
