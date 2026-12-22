# A single spectral condition characterizes the original complete realization

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $D$ be the seven-reading diagram after rank completion. Write $A$ for its algebra of distinguished operator graphs. A complete realization $V$ is faithful, computes arbitrary meets by literal intersections, and is complete in the old least-support metric. Write $\mathfrak c=2^{\aleph_0}$. We test rational operators $U$ preserving all old predicates on tuples, equivalently commuting with $A$ by [the module theorem](MODULES.md). A superscript $(n)$ means applying $U$ to each of $n$ coordinates.

**Theorem.** Suppose $|V|\le\mathfrak c$. The following conditions are equivalent.

1. $V$ is isomorphic to the original arithmetic realization on every completed label.
2. The entire original enlarged rank diagram can be realized on $V$ over those labels, including the shear and its conjugator.
3. There is a ranked extension on $V$ by one such operator with the [generic rank law](SPECIALIZATION.md) for all finite constructions with old parameters.
4. There is such an operator $U$ satisfying the purely algebraic condition
   $$
       \boxed{\quad U^{(n)}-a\text{ is bijective on }V^n
                 \quad(n\ge1,\ a\in M_n(A)).\quad}                  \tag{1}
   $$
5. Every nonzero central part has density $\mathfrak c$ in the old metric.
6. A field of cardinality $\mathfrak c$ acts preserving every completed label. Equivalently this holds for $\mathbb Q_2$.

One can replace condition 4 by a test on $V$ alone. For one fixed binary shift $S\in A$ as constructed in Section 3, require $U-a$ injective for every $a\in A$ and $U-S$ onto. The [unary theorem](UNARY.md) proves this and the [arbitrary-density version](LARGE.md) gives the exact criterion beyond continuum.

There is **no hypothesis on new supports** in condition 3. Condition 4 does not ask for a rank on any new label. The implication from 4 to 5 holds without a cardinality bound, with density at least $\mathfrak c$. This strengthens the alternate [proof using moments](MAXIMAL.md). The assertions are about existence. In going from 4 to 2 we may obtain another operator.

The [classification by multiplicity](MULTIPLICITY.md) proves $5\Leftrightarrow6\Leftrightarrow1$, since the complete original realization carries $\mathbb Q_2$ and has cardinality continuum. Transport proves $1\Rightarrow2$. The [specialization theorem](SPECIALIZATION.md) gives $2\Rightarrow3$. For $3\Rightarrow4$, the rational pencil $tI-a$ has rank tending to $n$ along distinct rational specializations by interpolation and its identity leading coefficient. Hence it has rank $n$ at $U$. Surjectivity and zero kernel follow by strictness and rank-nullity in the enlargement. It remains to prove $4\Rightarrow5$.

## 1. A density lemma for metric groups

Let $F:G\to H$ be a continuous additive bijection between complete abelian groups with translation-invariant metrics. If $F^{-1}$ is discontinuous then $G$ has density at least $\mathfrak c$.

Indeed there is $\epsilon>0$ such that $C=\overline{F(B_\epsilon(0))}$ has empty interior. Otherwise the differences of the closures for balls of half the given radius show that every such closure contains a neighborhood of zero. For any $\eta>0$ take radii $\eta_j>0$ with sum less than $\eta$ and neighborhoods $W_j$ of zero of diameters tending to zero inside the corresponding closures. Starting at $y\in W_1$, choose $x_j\in B_{\eta_j}(0)$ bringing the residual after subtraction of $F(x_j)$ into $W_{j+1}$. This is possible by closure and openness of the neighborhoods. The $x_j$ sum to a preimage of $y$ of size less than $\eta$, proving continuity of the inverse.

For the closed nowhere dense $C$ just obtained, construct a binary tree of nested closed balls of positive radii in $H$, with diameters tending to zero. Inside each open parent ball take two points with difference outside $C$, possible since a translate of $C$ has empty interior. Shrink their closed balls inside the parent so every difference across them stays outside $C$. Since $0\in C$ they are disjoint. Completeness gives a point on every infinite branch. Their preimages form an $\epsilon$-separated set of size $\mathfrak c$. This argument uses no countability of the groups and no additional set-theoretic hypothesis.

## 2. Orbits with arbitrarily large independent pieces

Choose the compatible binary system and shift of Section 3 once on the whole space. Work on any nonzero central part and normalize its rank to one. All the diagonal pieces in each level stay equivalent there, with the same normalized ranks. The operator and the inverses in (1) respect this splitting because the central projection commutes with them. All matrices in the restricted algebra extend by zero elsewhere. Condition (1) therefore holds on the part, again denoted by $V$.

A finitely generated submodule of $V$ is closed and a finite direct sum of modules $Ae$ with $e$ idempotent. Add generators one at a time by [cyclic splitting](MODULES.md#3-cyclic-coordinates-and-arbitrary-prescribed-independent-families). Its dimension function on the chamber is the sum of the corresponding local ranks. These functions are additive for split sums and monotone for injections. One can represent maps between finite lists of left ideals by right multiplication by matrices and use [local profile comparison](COMPLEMENTS.md#5-passing-to-the-whole-chamber). A surjection onto $Ae$ splits by lifting $e$ and multiplying the lift by $e$. A module $Ae$ can be split with prescribed measurable subprofiles by the same comparison.

There is no nonzero finitely generated $U$-invariant submodule. Otherwise take finitely many generators $x_1,\ldots,x_s$. Their images are $A$-linear combinations of that same list. The nonzero column of generators is killed by $U^{(s)}-a$ for the matrix of coefficients, contradicting (1).

Choose $x$ with positive cyclic dimension almost everywhere on the part. In a cyclic decomposition the central supports of the generators cover by faithfulness. A countable subfamily covers almost everywhere by taking finite unions tending to supremal mass. Paste one such generator on each disjoint piece of this cover.

Consider the closed finite submodules
$$
                H_j=\sum_{0\le i<j} A U^i x,\qquad H_0=0 .
$$
Let $F_j$ be a complement to $H_j$ in $H_{j+1}$ and $e_j$ its dimension function. The map induced by $U$ from $H_{j+1}/H_j$ to $H_{j+2}/H_{j+1}$ is surjective, since the new generator is the image of the preceding one. Thus $e_j$ decreases pointwise almost everywhere.

In fact
$$
                           \sum_{j\ge0} e_j=\infty
                                  \quad\text{almost everywhere}.  \tag{2}
$$
The closure of the union is the completed direct sum of the $F_j$ and is invariant under $U$ by continuity of $A$-linear maps. If the sum were finite on a positive event it would be bounded by some integer $m$ on a positive subevent. There the closure is finitely generated by [the classification](MULTIPLICITY.md#2-the-separable-part). Assign the successive lengths of the $e_j$ inside $[0,m]$ and regroup by the $m$ unit intervals. This realizes the closure as at most $m$ cyclic summands. It is nonzero there by the choice of $x$, a contradiction. No uniform lower bound on the individual $e_j$ is needed.

**Claim.** For every $n\ge1$ and every idempotent $p$ of constant local rank $1/n$ there is $w=pw$ such that
$$
     (Ap)^n\longrightarrow V,\qquad
             (b_0,\ldots,b_{n-1})\longmapsto
                        \sum_{i=0}^{n-1} b_i U^i w                 \tag{3}
$$
is injective.

Divide the filtration into successive groups of $n$ layers starting at $j=0,n,2n,\ldots$. For each group the map
$$
                  F_j\longrightarrow H_{j+n}/H_{j+n-1}
                         \simeq F_{j+n-1},\qquad
                      y\longmapsto [U^{n-1}y]
$$
is onto by the preceding surjections. Split it and take a piece $C_j$ of the section with profile $c_j\le e_{j+n-1}$. For $0\le i<n$ the map $U^i:C_j\to H_{j+i+1}$ is injective modulo $H_{j+i}$. Indeed applying $U^{n-1-i}$ to any failure would give a failure at the last layer. Thus the submodules $U^i C_j$ are jointly independent over all these $i,j$, by looking at the highest nonzero layer in any finite relation.

Since $e_j$ decreases and (2) holds, the sum of the last entries of the successive groups diverges almost everywhere. Otherwise the sums of the following groups are bounded in total by $n$ times that finite sum, plus the initial group. Truncate the cumulative sum of these last entries at $1/n$ to choose $c_j$ with sum exactly $1/n$. The closed sum $C$ of the $C_j$ is isomorphic to $Ap$ by profile comparison and the countable regrouping in [the multiplicity theorem](MULTIPLICITY.md#2-the-separable-part). Its first $n$ iterates are still independent. In detail, the map adding the $U^i C_j$ from the algebraic direct sum of $n$ copies of $\bigoplus_j C_j$ is an injective $A$-linear map, hence isometric for the module norm. On completing it remains injective. Completion of a finite direct sum is the direct sum of the completions, by the maximum and sum bounds on the metric. Taking $w$ to be the image of $p$ under an isomorphism $Ap\to C$ proves (3).

## 3. One old map forces a discontinuous inverse

Inside the old algebra choose compatible binary matrix units by successively dividing the unit and then one summand into equal halves and transporting the split to its equivalent copies. The profiles of the $n=2^k$ projections at level $k$ are $1/n$ everywhere. Index them by the residues modulo $n$, so each refinement gives the two lifts of a residue. The cyclic permutation matrices $S_n$ have a rank limit $S\in A$. In passing to the next level, only the columns at the last old residue need to be changed. The discrepancy is at most $1/n$ and these bounds sum. The inverse matrices also converge by the difference-of-inverses identity. Thus $S$ is an old unit. It permutes the $n$ projections by adding one, since every finer permutation does so. If $p$ denotes the first projection at level $n$, the $n$ images of $S^i p$, $0\le i<n$, sum directly to the whole space.

For this $p$ choose $w$ by (3), and form
$$
                       y_n=\sum_{i=0}^{n-1} S^{n-1-i} U^i w .
$$
Its old support norm is exactly one. Indeed if $a y_n=0$ for $a\in A$, (3) gives $a S^{n-1-i}p=0$ for every $i$. The images just listed span, so $a=0$. This forces full support by the projection off any proper proposed support.

On the other hand $U$ commutes with $S$ and
$$
                (U-S)y_n=U^n w-S^n w,\qquad
                \big|(U-S)y_n\big|\le 2/n .                        \tag{4}
$$
Both terms have support of rank at most $1/n$ since $w=pw$, $U$ is $A$-linear, and $S^n$ is distinguished. The map $U-S$ is continuous for the old metric, with Lipschitz constant at most two. It is a bijection by (1). Formula (4) proves that its inverse is discontinuous. Section 1 gives density at least continuum. This works on every nonzero central part and completes the theorem.

### Exactly which tests were used

The necessity proof only needs **injectivity** of the matrix differences in (1), together with surjectivity of the single difference $U-S$ for this choice of binary shift, including on the central parts. The latter follows from global surjectivity since $U-S$ commutes with their projections. Conversely the original generic law supplies all these conditions. Thus within the stated size bound even this smaller list characterizes the original realization.

A discontinuous inverse in (4) is compatible with the larger ranked diagram. Its graph is distinguished there and the new supports can be much smaller than the old supports. Continuity for the old vector metric is the point at which the two diagrams differ.
