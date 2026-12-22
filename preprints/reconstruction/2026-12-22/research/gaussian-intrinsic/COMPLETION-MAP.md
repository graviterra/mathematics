# Completing the vectors by the ranks of finite observations

**Graviterra · Gaussian flags and reconstruction · Written theorem**

The rank completion of a diagram is unique. Its realization on specific vectors can lose information. Here is a way to measure exactly what disappears. For the shear this construction uses the old orbit growth rate as a metric. It also explains why the [finite classification](ENVELOPES.md) and the [complete conjugacy theorem](NONAMBIENT.md) produce different answers.

Let $K$ be as in [the simultaneous classification](SCALAR-MODULES.md), $S=A\otimes_B K$, $D_0$ the finite constructions over all old labels with the named graphs, $D_1$ their rank completion, and $P,C$ their respective algebras of graph operators. Thus $S\subseteq P\subseteq C$. For the shear use $K=B(t)$. Naming all its graphs adds no finite terms, since nonzero polynomial inverses use swapped graphs. Use complete faithful old models of size at most continuum.

For a realization $H$ of the finite tests with the intersections and cosets of [condition 1](ENVELOPES.md#1-the-result-and-the-hypotheses-on-intersections) put
$$
                |x|_0=\inf\{r(L):L\in D_0,\ x\in L(H)\}.
$$
For the shear, this equals the [normalized growth of the old support](FINITE-RESOLVENT.md#4-the-least-possible-rank-of-a-finite-test) of the successive iterates. Let $\widehat H_0$ be the completion for this metric.

**Theorem.** If $H=H_K(V)$ corresponds to the complete old model $V=\widehat{\bigoplus}_i Ap_i$, then
$$
                  \boxed{\quad\widehat H_0\simeq
                   \widehat{\bigoplus}_i C p_i .\quad}             \tag{1}
$$
The isomorphism respects the enlarged labels defined below. Thus the finite-test multiplicity passes to the completed vector space. In particular the class corresponding to $V=A$ completes to the regular module $C$, and the class corresponding to $W$ completes to a completed free sum of $\mathfrak c$ copies of $C$.

If $[K:B]=\infty$, **none** of these $H$ are complete for $|\cdot|_0$. Even when the full label diagram is already interpreted on the very same $H$, the old identity on vectors induces a canonical surjection
$$
                   \Pi:\widehat H_0\longrightarrow H_{\rm full}   \tag{2}
$$
whose kernel contains $\mathfrak c$ uniformly separated points on every nonzero central part. These points account for the maximum possible density there. In fact the kernel itself is isomorphic to the completed free $C$-sum on $\mathfrak c$ generators, even when $K$ is uncountable. Finite field degree gives an isomorphism in (2) instead.

## 1. The algebra of finite graphs is dense

For any finite label $L$ take an old complement by [old transversality](NONAMBIENT.md#3-exact-transversality-by-old-maps). Projection onto $L$ along it has graph in the finite tests. Every finite matrix over $P$ has a generalized inverse over $P$ by old complements to its kernel and image, and the same holds for $C$ on completed labels. The two algebras therefore interpret their labels by idempotent images as in [the module description](MODULES.md#2-the-metric-and-the-exact-representation-theorem).

For a graph $G$ of an operator $c\in C$, take a finite binary relation $L$ at rank distance less than $\epsilon$ from $G$. Its vertical space has rank below $\epsilon$. Split that vertical space off inside $L$ using an old complement in the output. The remaining graph $L'$ defines a partial operator on a finite unary domain. Extend by zero along an old complement to that domain. The resulting graph belongs to $P$. It agrees with $G$ on the first projection of $L'\cap G$, of rank greater than $1-2\epsilon$. Hence the operators are within $2\epsilon$ in rank. This proves density.

The metric $|\cdot|_0$ is separated, since an infimum zero would give a literal meet zero. It equals $\inf\{\ell(a):a\in P,\ ax=x\}$ by projecting onto finite labels. The triangle inequality and
$$
             |ax|_0\le\min(\ell(a),|x|_0)
$$
follow by the finite projection argument for the module metric. By density the action of $P$ extends uniquely by continuity to an action of $C$ on $\widehat H_0$. The same bound holds for the completed norm there. In particular the completed norm is bounded above by the $C$-module norm. Equality and faithfulness follow from the row description in Section 2.

## 2. Proof of the completion formula

Choose an essential sum $F=\bigoplus_i Sp_i$ in $H$ as in [the scalar module proof](SCALAR-MODULES.md#2-the-reference-and-the-module-criterion). Let $w_i$ correspond to $p_i$ in that sum. For any finite list of distinct indices, the tuple of these generators lies in exactly the finite predicates containing the product of the old images of the $p_i$. Indeed each finite predicate is the [intersection of kernels of rows over $S$](NONAMBIENT.md#5-all-finite-predicates-are-intersections-of-row-kernels). It is itself a finite label, so this meet is literal on $H$. A row killing the tuple satisfies $a_i p_i=0$ for every entry by the direct sum. The converse follows from $p_iw_i=w_i$.

By taking a finite matrix preimage, a vector $\sum_i a_i w_i$ with $a_i\in P$ on finitely many indices has least finite support the image of the row $(a_i p_i)$. Thus
$$
           \left|\sum_i a_i w_i\right|_0=\ell((a_i p_i)_i).
$$
The $P$-span of $F$ is an isometric algebraic direct sum $\bigoplus_i Pp_i$, with the norm given by the rank of the row. This is exactly the module norm on the corresponding finite rows over $C$, since a left multiplier fixes the row precisely when it fixes its image pointwise.

That $P$-span is dense in $H$ for $|\cdot|_0$. Given $x\in H$, the left ideal $I_x=\{a\in S:ax\in F\}$ is essential. Indeed for each nonzero left ideal $J$ either $Jx=0$ or $Jx$ meets $F$ nontrivially. For each $\epsilon>0$ choose a finite column $M$ in $I_x$ with kernel rank below $\epsilon$ by [the essential ideal argument](SCALAR-MODULES.md#3-recovering-the-multiplicities-without-a-degree-function) at $q=1$. Choose a finite generalized inverse $G$ over $P$. Then $GMx$ belongs to the $P$-span of $F$ and $x-GMx$ belongs to the finite kernel of $M$. Hence its size is below $\epsilon$. Completing the rows and using density of $P$ in $C$ proves (1). This identification is $C$-linear since it is $P$-linear on the dense rows and both actions are rank continuous. The [tail formula for rows](MODULES.md#3-cyclic-coordinates-and-arbitrary-prescribed-independent-families) identifies the completed row norm with the $C$-module norm, proving the asserted equality. The old central carriers cover the chamber, and [old transversality](NONAMBIENT.md#3-exact-transversality-by-old-maps) gives the same comparison on all completed labels. Thus (1) is faithful on the enlarged diagram.

## 3. The comparison with a given interpretation

Suppose now $H$ itself has a complete enlarged interpretation realizing the given finite predicates on these vectors. The [automatic support and completeness theorem](NONAMBIENT.md#4-the-new-supports-and-cosets-are-automatic) applies to the generated complete diagram. Its support norm $|\cdot|_1$ satisfies $|x|_1\le|x|_0$. Thus the identity on $H$ extends to (2), a contraction onto $H_{\rm full}$ because the image already contains every original vector. This map is $P$-linear and by continuity $C$-linear.

If $d=[K:B]<\infty$, then $|x|_1\le |x|_0\le |x|_D\le d |x|_1$ by [the finite degree estimate](NONAMBIENT.md#7-finite-field-degree-and-the-isomorphism). Hence $H$ is already complete for $|\cdot|_0$. The identity is an isomorphism of the two $C$-modules, which by the module norm implies equality of the two norms. Every class in this case has such an enlargement by [finite degree classification](SCALAR-MODULES.md#4-finite-degree).

Suppose $[K:B]=\infty$. For every $0<\epsilon<1$ there are $\mathfrak c$ vectors $v_\alpha$ on these same vectors with
$$
              |v_\alpha|_1\le\epsilon,\qquad
              |v_\alpha-v_\beta|_0=1\quad(\alpha\ne\beta).          \tag{3}
$$
In [the construction of free vectors](NONAMBIENT.md#6-continuum-independent-vectors-for-the-finite-tests), omit every block with index below $k_0$. The tail operator defining each vector has enlarged rank at most $\sum_{k\ge k_0}2^{-k-1}=2^{-k_0}$. The independence proof uses arbitrarily large indices, so it is unchanged. Each difference of distinct free vectors has no nonzero $S$-annihilator. The row-kernel description of finite terms then gives finite size one. The same argument applies on any nonzero central event with normalized ranks.

It follows that the kernel in (2) is large. By [closed submodule splitting](MODULES.md#4-splitting-and-the-endomorphism-algebra) choose a closed complement to that kernel. Its map to $H_{\rm full}$ is a $C$-linear bijection and hence isometric by the norm formula. Write $j$ for its inverse. Denote the inclusion of $H$ into its finite-metric completion by $i$. Then the vectors
$$
                        i(v_\alpha)-j(v_\alpha)
$$
lie in $\ker\Pi$ and have mutual distances at least $1-2\epsilon$ there, by (3). Use $\epsilon<1/2$. On every positive central event this gives density at least $\mathfrak c$, and the bound in the other direction follows from the initial cardinality. 

The exact isomorphism type needs no separability. The enlarged support of each $v_\alpha$ in (3) has **local** profile at most $\epsilon$ almost everywhere, since the same tail estimate holds on each central event. Its complement therefore contains a summand of constant profile $1/2$. Choose an idempotent $b_\alpha\in C$ projecting onto that summand and killing $v_\alpha$ in $H_{\rm full}$. The $i(v_\alpha)$ generate independent free $C$-modules inside $\widehat H_0$. Indeed for finite rows over $P$ the norm of their combination equals the rank of the row by Section 2 applied to this free $S$-family, and continuity extends that equality to all rows over $C$. Consequently the vectors
$$
                           b_\alpha i(v_\alpha)\in\ker\Pi
$$
generate an independent sum of copies of $C b_\alpha$. Two such modules together give a free copy of $C$ by profile comparison at $1/2$. Thus $\ker\Pi$ contains $\mathfrak c$ free copies, and [absorption](MODULES.md#3-cyclic-coordinates-and-arbitrary-prescribed-independent-families) identifies the kernel with their completed free sum.

Finally, if any $H$ in the theorem were complete for $|\cdot|_0$ in infinite degree, (1) would realize the full diagram on $H$ itself with the same finite tests. The resulting map (2) would have zero kernel, contradicting the preceding argument. This proves incompleteness in every case of infinite degree.

[The general growth formula](GROWTH.md) computes both multiplicities directly and identifies the quotient of (1) by the initial vectors even when (2) cannot be formed.
