# Graviterra | Entire hidden scalar fields inside the original arithmetic table

**Written theorem** · [The exchange theorem](CONJUGACY.md) · [Earlier lifting argument](LIFTING.md) · [The exterior adjoint](DUALITY.md)

The unmarked field question admits a stronger answer on the original mixed-characteristic stages. All the operators of a second copy of the 2-adic field can have graphs **in the very same arithmetic table** as ordinary multiplication. The tensor shear itself can be prescribed as one of them.

## 1. Statements

Write $K=\mathbb Q_2$, $B$ for the [countable old coefficient field](DEPTH.md), and $k$ for the relative algebraic closure of $B$ in $K$. Work on the original function space $W$, with its full arithmetic table $\mathcal H$, its old Gaussian labels $D$, and its frame permutations. Let $M$ denote ordinary arithmetic multiplication. In this note a hidden field acts by graphs in $\mathcal H$, commutes with all frame permutations and preserves every old label setwise on tuples for each nonzero element.

**Theorem.** Fix $c\in K$ transcendental over $B$. There is a hidden field embedding $\iota:K\hookrightarrow\operatorname{End}_{\mathbb Q}(W)$ such that
$$
 \boxed{\quad
   \iota(c)=U,\qquad \iota|_k=M|_k,\qquad
   M_K\cap\iota(K)=M_k,\qquad
   K\otimes_k K\hookrightarrow \operatorname{End}_{\mathbb Q}(W).
 \quad}                                                         \tag{1}
$$
The last map takes $a\otimes b$ to $M_a\iota(b)$ and every nonzero image is invertible in the arithmetic graph algebra. A single rational linear involution on $W$ fixing all the Gaussian labels and commuting with all frame permutations interchanges these two fields element by element. The involution itself cannot preserve the entire arithmetic table.

In fact the hidden operators can be chosen inside an **algebraically closed** field of arithmetic graphs of transcendence degree continuum over $k$. One may prescribe any countable subfamily of the [original independent block shears](../gaussian-shear-rank/README.md#6-simultaneous-extension-to-many-independent-scalars) as well as the all-slot shear, matching a list of algebraically independent elements of $K$ over $k$. The construction adds continuum many independent block operators with a choice of indices depending on depth. It does not prescribe the original uncountable list in advance. The [simultaneous construction](FULL-BLOCK-LIFT.md) removes this countability restriction inside $\mathcal H$ itself. The [abstract extension theorem](SYMMETRY.md) addresses group actions on several copies.

There is a second version respecting the exterior adjoint. A self-adjoint hidden copy can contain $U+U^{-1}$. No hidden copy of $K$ normalized by the adjoint can contain $U$ itself.

## 2. Matrix multiplicity on a negligible fraction of the slots

Recall the [finite model](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/SEVEN.md). At depth $N$ there are $m=2N^4$ exterior slots per frame component. Each original block operator uses one of $N$ disjoint blocks of $N$ slots. Reserve a further $b=N$ slots disjoint from these blocks. Small depths may be ignored. The all-slot operator $U_N$ still acts on the reserved slots.

In an integral basis the one-slot shear is the direct sum of four identical trivial lines and two identical shear planes. Thus it is a direct sum of two copies of the **same** four-dimensional operator. The action on the reserved slots, after integral reordering, is
$$
                              I_{2^b}\otimes H_b .
$$
Ordinary scalars, the all-slot shear and all block shears therefore commute with matrices acting just on this multiplicity factor. For any fixed $d$ take $\lfloor 2^b/d\rfloor$ identical blocks of a $d\times d$ matrix there and zero on the remainder. Matrix units obey their multiplication rules exactly and their diagonal sum misses normalized rank less than $d/2^b$.

These arithmetic matrix units preserve all old labels by inclusion. Indeed an arbitrary map on $b$ slots changes the normalized score in an adapted basis by at most $2b\|w\|_1/\sqrt m$ for weights $w$. The mass of this strip tends to zero for every nonconstant cut. The constant cases hold directly. Preservation by inclusion passes to every old term and its limits by linearity and rank continuity. The matrices are identical on all frame components.

Enlarge the prescribed block list to a countably infinite one $V_1,V_2,\ldots$ of distinct original block operators. For fixed $r$ the variables $U,V_1,\ldots,V_r$ are algebraically independent even over ordinary $K$. Every nonzero polynomial in them acts invertibly by [the block estimate](../gaussian-shear-rank/README.md#6-simultaneous-extension-to-many-independent-scalars). In particular the field
$$
                       F_r=k(U,V_1,\ldots,V_r)
$$
acts inside the arithmetic graph algebra, commuting with the matrix units. The latter thus give a unital representation of $M_d(F_r)$ in the arithmetic graph algebra for every fixed $d$. The actions preserve old labels by inclusion. Any finite extension $L_r/F_r$ embeds in these matrices for $d=[L_r:F_r]$ by the regular representation. Nonzero field elements and their inverses therefore preserve every old label setwise. This argument uses **multiplicities of the actual shear**, so the variable $U$ has remained the prescribed operator on every slot.

## 3. One field with all algebraic roots

We explain the passage to a single field since different regular matrix representations need not be compatible. We do not take their union.

Enumerate the countable field $k$. In a chosen algebraic closure $\overline F_r$ form finite lists $P_{j,r}$ for $0\le j\le r$. Start $P_{0,r}$ with $0,1$, the first $r$ constants, and the $r+1$ displayed variables of $F_r$. At step $j+1$ retain the previous list and append all sums, negatives, products and nonzero reciprocals of its members, and all roots of all nonzero polynomials of degrees $1$ through $j+1$ with coefficients in that list. Use one entry per field element. The field $L_r=F_r(P_{r,r})$ is a finite extension.

For fixed $r$, represent $L_r$ as in Section 2. Choose stage submodules representing the graphs in the final finite list. We can and do use the original graphs for the variables and the fixed scalar representatives for the constants. Other entries are finite graph expressions, allowing inverse relations. All representatives can be taken identical across the 168 components. At this fixed level each of the following finite checks has defect tending to zero as $N$ tends to infinity.

* Domain deficiency and vertical kernel rank for each graph, including for the swapped graph of each nonzero entry.
* Rank distances for each addition and multiplication identity among listed entries and the ordinary zero and identity graphs.
* Inclusion defects on the first $r$ cuts in a fixed countable dense list, together with their frame relabelings. For an image $Y$ and a cut $P$ the defect is $r(Y+P)-r(P)$. Include the inverse relations of all nonzero entries.

For clarity these are ordinary limits at fixed $r$. The matrix-unit, strip and nonzero-polynomial estimates work for every free ultrafilter at this level. The finite graph expressions therefore obey the stated identities for every such ultrafilter, which implies ordinary convergence of the nonnegative defects. Alternatively choose sets of good depths in the original ultrafilter and take their successive finite intersections. The choice of $k$ is fixed throughout this construction.

Choose increasing thresholds $N_r\to\infty$ beyond which all these defects are less than $1/r$ and the first $r$ block variables use pairwise distinct blocks. Use the largest eligible level $r=r(N)$ at each depth. Thus $r(N)\to\infty$.

In the field ultraproduct of the $\overline F_{r(N)}$ take the subset $F$ of elements represented almost everywhere in $P_{j,r(N)}$ for **some fixed $j$ depending on the element**. This is a field. For each arithmetic operation on a finite list one may increase a common bound $j$ by one. Given any polynomial over $F$ of positive degree, increase the bound also to exceed that degree. Its leading coefficient is nonzero on a large set. Choosing roots there produces an element of $F$. Thus $F$ is algebraically closed.

Read any such sequence using its selected stage graphs. Agreement almost everywhere gives identical operators. The vanishing graph defects guarantee total maps by the arithmetic graph criteria, and the tested field identities give a unital ring homomorphism. Since $F$ is a field it is injective. The tested cut inclusions for the entries and inverses pass to all cuts and then to $D$ by continuity. This gives a hidden field in $\mathcal H$ containing the indicated countable family with its original actions. No compatibility across different levels is required.

## 4. Independence over the whole ordinary field

The list already contains continuum many further independent variables in its limit. At level $r$ take indices from the last half of $1,\ldots,r$. Choose distinct indices for all strings of length $\lfloor\log_2\lfloor r/2\rfloor\rfloor$ once $r\ge 2$, and assign each infinite binary string the index of its prefix. Each index eventually leaves every fixed finite initial list. Any finitely many distinct strings eventually specify different indices. The corresponding variable sequences belong to $F$ at step zero.

Let $X$ denote the all-slot variable, all fixed listed block variables and these moving block variables. Each finite sublist of the block variables uses disjoint blocks of size $N$ at all sufficiently large depths. The remainder of the slots for the all-slot independence argument still has size tending to infinity. Thus the block estimate works with **every fixed polynomial over ordinary $K$**. Its leading coefficient has fixed finite valuation after clearing denominators. No uniform bound over the coefficients of $K$ was needed in Section 3. Consequently $X$ is algebraically independent over $M_K$ with nonzero polynomial differences invertible, and $K(X)$ acts as an arithmetic graph field. In particular $F$ has transcendence degree continuum over $k$, since the whole table has cardinality at most continuum.

Let $E$ be the relative algebraic closure of $k(X)$ in $F$. It is algebraically closed. We claim that the product map
$$
               E\otimes_{k(X)} K(X)\longrightarrow
                       \operatorname{End}_{\mathbb Q}(W)
$$
is injective with field image. The actions commute because $K$ acts by central operators. For the field assertion use the [regularity argument](LIFTING.md#3-two-commuting-copies-of-the-2-adic-field). Since $k$ is relatively algebraically closed in $K$ in characteristic zero, $E\otimes_k K$ is a domain. Localizing it at the nonzero polynomials in $K[X]$ gives the displayed tensor product. The polynomial subring embeds by linear independence of the monomials in $E$ over $k$. The localized domain is algebraic over $K(X)$ and hence a field. Its unital representation is injective. In particular the product map on $E\otimes_k K$ itself is injective and all its nonzero values are units. Every nonzero member of the joint field preserves $D$, by inclusion for the generators and arithmetic graph rank-nullity for inverses.

## 5. The embedding and exchange

Choose a transcendence basis of $K/k$ containing the prescribed independent elements. It and $X$ have the same cardinality, and a matching can retain the countable prescription. Extend the resulting embedding of rational function fields into $E$ to all of $K$, since the remaining extension is algebraic and $E$ is algebraically closed. Explicitly a maximal partial extension by inclusion of intermediate fields exists by the union-of-chains argument. If its domain were proper, a root of the image minimal polynomial of an omitted element would enlarge it. Call the resulting embedding $\iota$.

The independence in Section 4 proves (1), including the intersection by taking a $k$-basis containing one. The flip on the two copies of $K$ extends to their joint fraction field. Its action on their generated ranked diagram is well defined by [coefficient transfer](VARIABLE.md#2-a-coefficient-calculation-without-conjugators). All these graphs now lie in the original arithmetic table, so [the arithmetic matching theorem and doubling argument](CONJUGACY.md#4-one-involution-exchanges-a-whole-transcendence-basis) realize the flip by a rational involution on the very same vectors. The construction on each component is identical. To apply matching first on a single component, the old ranks and splitting assumptions hold there by the frame comparison. The new graph field identities and nonzero invertibilities hold on every component because their representatives are identical. Repeating this lift on each component gives the claimed frame equivariance. The resulting involution cannot normalize the full arithmetic table, since it takes $M_c$ to the noncentral $U$.

The two fields thus coexist **inside** one arithmetic table. One is central there and the other is not. The intrinsic ambiguity in the old Gaussian diagram is realized by actual arithmetic graphs on both sides.

## 6. A stable copy for the exterior adjoint

Use the adjoint and the total-score projection $z$ from [the duality theorem](DUALITY.md). Every $a\in E$ commutes with $z$ since its graph action preserves the old labels. Its adjoint commutes with $z$ as well since $z^*=1-z$. For nonzero $a$ the adjoint preserves every old label setwise by duality. Frame permutations are isometries for the exterior pairing, so the adjoint still commutes with them.

Define
$$
                        j(a)=z a+(1-z)a^* .
$$
This is a unital field embedding because the two complementary corners multiply independently and $E$ is commutative. It fixes $M_k$ and is pointwise self-adjoint. Every self-adjoint element of $E$ is left in place. In particular $U+U^{-1}$, transcendental over $k$, belongs to $j(E)$. As above we may embed $K$ in $j(E)$ over $k$ taking the prescribed transcendental $c$ to this element.

Conversely any adjoint-stable copy of $K$ in the arithmetic algebra is fixed pointwise by the adjoint. Indeed the restriction is a field automorphism, and $\mathbb Q_2$ admits no nonidentity field automorphism. The ring $\mathbb Z_2$ is definable by the square test $1+8x^2$ [proved in the arithmetic calculation](ARITHMETIC.md). Hence every automorphism preserves $2^n\mathbb Z_2$ and fixes each ordinary integer residue representative, so fixes every digit of each integral element and then the fraction field. Since $U^*=U^{-1}\ne U$, the indicated obstruction follows.
