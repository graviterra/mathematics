# Nested scores with correlated weights

A cut can depend on *which* directions are occupied inside a point space. It may distinguish two positions even when the total occupancy is identical. The following bound allows this extra information, and also allows the directions in one score to be statistically dependent. It uses no assumption that a reading extends to an invariant rule on unmarked supports.

**Result.** In the model below the worst mean squared frame error is at least **1/2** for a common scoring rule. Exact signed opposition within the model also gives this bound, even if the rules were specified separately. For arbitrary point-dependent rules and only the positive frame laws, the bound is **2/7**. The argument uses the three-bit geometry, but the score comparison works with arbitrary finite, exchangeable lists of numerical weights.

## Model

In each slot $j$ there is a rational space $V_j$ of dimension $n_j$ with seven ordered, internally flagged subspaces $A_{p,j}$, all of dimension $m_j$. Each outside point meets the entire span of any binary line trivially. Thus $n_j\ge 3m_j$. An ordered basis of a point space displays its internal flag by prefixes. Refine to a full internal flag if needed.

Take a finite direct sum of sectors. Each sector is a finite-dimensional rational algebraic representation of $\prod_j\mathrm{GL}(V_j)$ over the rationals. Examples include products of exterior powers, symmetric powers and their duals. Different degree tuples can appear in any multiplicities. A choice of basis in each slot gives a diagonal torus, with simultaneous integer weights attached to all the basis positions. To see the splitting directly, expand the representation of the diagonal torus in Laurent monomials. Comparing the coefficients in the identity for multiplying two diagonal elements shows that the coefficient matrices are mutually annihilating idempotents with sum the identity. Their images are the weight spaces.

Conditional on the sector, draw a weight vector with probabilities proportional to weight-space dimensions. The sector itself is drawn proportionally to its dimension. The weight law is invariant under arbitrary permutations of positions separately in each slot, because permutation matrices carry the weight spaces to one another. For an exterior power the weights are bits of fixed total. For a symmetric power the weights are nonnegative integers of fixed total. More general sectors can have negative weights. Independence of the entries is unnecessary.

For each positive reading $p$ assume the following description of its flag. In **every** choice of bases displaying its ordered point spaces, its score on a weight space is a fixed function $f_p$ of the sector and the weights on those ordered positions alone. This description requires intrinsic upper cuts. An arbitrary function on a single chosen basis need not work. For example, assigning nonnegative descending grades to the point directions, zero outside, then using a nondecreasing function of the slotwise weighted sums gives intrinsic cuts. Indeed each elementary change adding a higher direction to a lower one can only raise the weight sum. Conjugation by the diagonal torus shows that the coefficient of degree $k$ in that elementary unipotent action transfers $k$ units in that direction, with $k\ge0$ since the action is polynomial on the unipotent subgroup. Such changes, diagonal scalings, and basis changes on the outside positions generate the allowed changes of basis.

Every positive binary frame has independent centered scores of variance one. Its three flags split together by using the disjoint ordered positions of that frame. For flags $H,L$, use $d^2(H,L)$ for the mean squared score difference in a splitting of those two flags. Write $D$ for the maximum over positive frame totals, optionally including the negative comparisons as well. No further matrix-independence assumption is needed here.

## 1. Which comparisons to use

Choose $p$ uniformly among the seven points, then a frame $C$ uniformly among the sixteen missing $p$. Choose $q$ uniformly among the elements of $C$ that can be replaced by $p$ to give a frame $B$. There are three choices when $p$ is the binary sum of all three members of $C$, and two otherwise. The former condition is equivalent to $q$ being the sum of the members of $B$. Hence reversing the comparison by replacing $(p,C,q)$ with $(q,B,p)$ preserves the law.

In one slot, suppress $j$ and let $W_C$ be the span of the three point spaces of $C$. In a fixed ordered basis of $A_p$, select a subset $J_{p,C}$ mapping to a basis of the image in $V/W_C$. The selection can be made so that, for every $p$, each of its $m$ positions is selected at least four times as $C$ varies.

Here are the details. The six other points form three pairs under addition of $p$. The four exceptional frames summing to $p$ use one member of each pair. The twelve other frames use both members of one pair and one outsider. Group the sixteen frames into four groups, each containing one exceptional frame and one frame for each of the three full pairs. All four quotient maps on $A_p$ in each group are jointly injective. To see this, write the exceptional frame as $x,y,z$, and let $d=x+y,e=x+z,f=y+z$. A vector $v$ in all four kernels lies in $A_x+A_y+A_z$. For the full pair $x,f$, the extra point of the corresponding frame lies outside the line $x,f,p$. Its contribution must vanish by the separation hypothesis. Thus $v$ lies in $A_x+A_f$, and likewise in $A_y+A_e$ and $A_z+A_d$. Write $v=X+Y+Z$ in the exceptional frame. Its component in $A_x$ for the pair $x,f$ must be $X$ since $A_x$ misses $A_y+A_z+A_f$. The same holds for $Y,Z$. Therefore $2v=(Y+Z)+(X+Z)+(X+Y)$ lies in $A_f+A_e+A_d$, which misses $A_p$. Hence $v=0$.

Stack the four quotient matrices and choose a nonsingular $m$-row minor. Its determinant expansion by row blocks has a nonzero term. The corresponding disjoint sets of columns are independent in the respective quotient maps and partition all positions. Extend each to a basis of its image. Doing this in each group proves the coverage assertion. It permits any ordering of the original directions.

## 2. Obtaining private positions

The two frames share two points. In each slot let $U$ be the direct sum of the spaces of those two points. Project $A_p,A_q$ modulo $U$. Both images have dimension $m$. Their intersection has dimension $m-e$, where

$$
e=\dim(A_p+W_C)-3m=|J_{p,C}|=|J_{q,B}|.
$$

The displayed pivot sets give bases modulo that intersection. The following comparison of the two frame totals costs no more than the original one.

1. Scale $U$ by a parameter $t$ in every slot and fix a complement. Take the limit of the two total flags as $t$ tends to zero. The two unchanged points stay fixed. The other two ordered bases can be replaced by their projections onto the complement.
2. In the projected space let $D_p,D_q$ be the spans of the selected pivot vectors. These and the common intersection sum directly. Scale $D_p+D_q$ by $t$ and fix the common intersection and the remaining coordinates. Now replace each unselected vector by its projection onto the common intersection along its own pivot span. The selected vectors keep their original labels, including when a pivot is later than a retained vector.

For justification, on either side the actual basis before each step is obtained from the proposed limiting basis by a shear $I+h$ mapping the fixed complement into the scaled space and zero on the scaled space. The two sides can use different shears. The limiting cuts are invariant under the common scaling, since each uses a basis displaying that scaling. Conjugating the shear by the scaling gives $I+t h$, which tends to the identity in each representation, including representations with negative weights. At nonzero $t$ both flags underwent the same invertible map. At zero the dimensions of the individual cuts are unchanged while dimensions of their sums can only fall by the minor test on concatenated bases. Joint upper-tail masses can therefore only increase. Shifting scores to be nonnegative and summing over successive threshold increments proves that squared distance cannot increase.

In the intersection take a common splitting of the two induced internal flags on retained positions. This is valid because an upper triangular change among retained positions preserves the displayed internal flag when the pivots are held fixed, even when the labels interleave. Extend with the two private pivot bases and the common point bases. Both totals now split together. The shared readings cancel. The resulting comparison is between functions $F=f_p$ and $G=f_q$ of the sector and two lists of weights, with $m-e$ shared positions and $e$ private ones on each side per slot. In particular

$$
d_0=\mathbb E[(F-G)^2]\le D.
$$

## 3. Why only odd Walsh terms matter

Pair every one of the $m+e$ positions used by $F$ or $G$ with its own unused position in that slot. There is room since $n\ge3m+e\ge2(m+e)$. Here unused refers to the two functions after cancellation. Simultaneously swapping every pair gives scores $F',G'$. Their joint law equals that of $F,G$. Each cross pair $F,G'$ and $F',G$ uses disjoint supports, so has the law of the two distinct points in a frame by permutation invariance. Hence

$$
\mathbb E(FG)=\tfrac12\mathbb E[(F-F')(G-G')].
$$

This identity is the reason simple conditioning on the degree loses no constant. Conditional on the sector, the unordered values in each pair and all other values, the orientations are independent fair signs. Equal entries can be given irrelevant fair signs. Expand $F,G$ in the orthonormal Walsh basis of these signs, denoting conditional coefficients by $\widehat F(S),\widehat G(S)$. Simultaneously reversing all signs negates precisely the odd terms. Consequently

$$
\mathbb E(FG)=2\mathbb E\sum_{|S|\text{ odd}}\widehat F(S)\widehat G(S).
$$

Only sets of shared positions can contribute. For the ordered positions of point $p$ define

$$
w_{p,i}=2\mathbb E\sum_{S\ni i,\ |S|\text{ odd}}
        \frac{\widehat F(S)^2}{|S|},
\qquad
\kappa_p=\mathbb E(FF').
$$

The weights depend only on $p$ and its ordered position labels. The joint distribution of the original and replacement lists is independent of the particular pairing, and additional paired positions do not enter $F$. Summing gives $\sum_i w_{p,i}=\tfrac12\mathbb E(F-F')^2=1-\kappa_p$.

Write $L_{p,C}$ for the sum of these weights on the selected positions across all slots. Applying $2ab\le a^2+b^2$ to the shared terms yields

$$
d_0\ge\kappa_p+\kappa_q+L_{p,C}+L_{q,B}.
$$

Indeed every odd term touching a private position contributes zero to the cross product and loses at most its full square allocation in the estimate.

## 4. The bounds

The four-group coverage gives $\mathbb E_C L_{p,C}\ge (1-\kappa_p)/4$. By reversal symmetry, writing $\bar\kappa$ for the average over points gives

$$
D\ge \tfrac12+\tfrac32\bar\kappa.
$$

For a common scoring rule the duplicate $F'$ on disjoint positions has the law of a different point jointly with $F$. Then $\kappa_p=0$ and **$D\ge1/2$**.

The same holds for separately specified rules if every negative reading is given sectorwise by scalar weights in a basis dual to an adapted basis for its own ordered covector flag, and the required signed opposition holds. Indeed any two positive points share some opposite dual label. Pair each positive internal flag with that dual flag by simultaneous splitting in the original slot space, using annihilators to turn a dual flag into an ordinary one. In the resulting torus decomposition the two opposite scores are negatives on every weight space, since this common splitting has the required two-flag law. The two positive score functions thus agree after some permutation of the full basis labels separately per slot, using the common dual function in between.

For precision, arrange the first positive support as a coordinate set $A$, and the second as a set $B$ in this identification. The common function is invariant under every permutation outside $A$, and also under every permutation outside $B$. Choose a fresh set $T$ of the same size disjoint from both, possible since $n\ge3m$. A permutation exchanging $A$ with $T$ defines a disjoint duplicate of the first score. The same permutation applied to $B$ gives a set disjoint from $A$ as well. Thus the joint law with this duplicate is the actual law of the two distinct points in disjoint positions. This proves $\kappa_p=0$ without assuming the two scoring formulas are syntactically identical.

Even without a dual scoring model and for unrelated rules,

$$
\kappa_p+\kappa_q=\mathbb E[(F-G)(F'-G')]\ge-d_0\ge-D.
$$

The first equality uses the disjoint cross pairs again. The first inequality is Cauchy–Schwarz. Averaging gives $2\bar\kappa\ge-D$, hence **$D\ge2/7$**.

These are written deductions. The disjointness of the original degree-one supports from outside lines, the intrinsic score rule on ordered positions, and the representation of each sector are substantive hypotheses. The conclusions impose no universal obstruction on arbitrary finite rational markings.
