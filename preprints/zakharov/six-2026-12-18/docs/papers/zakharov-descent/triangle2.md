# Further exclusions for the doubled triangle

The [subsequent proof](triangle3.md) treats the remaining rank-two cases using middle-nine.

[Dimension-six triangle argument](triangle.md) · [Stabilization problem](README.md)

We use the hypotheses, notation and inputs of the [triangle argument](triangle.md). Write $l=L(4)$ and $m=L(5)$. In particular
$$
N\ge97,\qquad 4l\le 2m\le N-1,\qquad
2N=\sum_i(s_i+x_i),\qquad s_i\le m .
$$
The ranks $h_i$ refer to the full rational projections on the three sides, with the constant row omitted in the dimension count. These are written deductions, without a Lean replay.

## A binary row on every low-rank side

**Theorem.** With at least ten labels at every corner there must be a rank-three side whose full rational projection has lattice width greater than one. In particular the unordered ranks cannot be $(2,2,2)$, $(4,2,2)$ or $(5,2,2)$.

By the [triangle theorem](triangle.md#when-all-corners-have-at-least-ten-labels) at least two sides have rank two or three. Call these ranks low. On each rank-two side use the [binary splitting argument](triangle.md#ranks-4-4-2-and-5-4-2). Suppose every rank-three side has a rational binary row taking both values. Such a row is equivalent to lattice width one because the normalized columns generate the lattice. The binary row is independent of $1,t$ since $t$ takes three values. Its two layers each have affine dimension at most four. Both values occur at each level of $t$, since a constant value there would give affine dimension at most three and mass at most nine, whereas every corner has at least ten and $x_i>a_i$.

Each layer has at most $l$ labels. Call a layer rational if its deficiency is zero, terminal if its deficiency is at most one, and weak otherwise. A nonrational layer has at most 20 labels. A weak layer must have affine rank four and rational rank two, since the three levels force rational rank at least two. It has at most 18 labels and at most eight on its middle level, by the rank-two section count. Consequently
$$
\text{weak layer on side }i\quad\Longrightarrow\quad x_i\le17. \tag{1}
$$
Indeed the other layer's middle level has affine dimension at most three and so has at most nine labels.

For the specialization test use projective annihilators in the four-dimensional dual height space, as in the triangle argument. Each low-rank side marks a plane or line. A nonrational terminal layer marks a point on this subspace. A weak layer marks a line contained in the side's subspace and at most two further points on this line, by taking the terminal supports at its middle section. Its extreme levels must be covered on the other sides. A rank-four side marks one point, a rank-five side none. A rational layer contributes no mark, but is selected for the specialization.

We use the following consequence of the [four-subspace classification](four.md#step-1-separate-the-target-into-summands). At most three projective subspaces have simultaneous rational coordinates. So do four if one is contained in another. Indeed containment persists after projection to each direct summand, while every summand with nonrational parameter has four pairwise complementary nonzero subspaces. The listed discrete summands and all blocks with rational parameters have rational matrices.

### No rank-five side

In this case $\sum x_i\le56$. Every side has
$$
s_i\ge2N-2m-56\ge N-55\ge42 .
$$
If it had a weak layer, (1) would improve the bound to $s_i\ge N-54>l+18$, impossible. No side can have two nonrational layers, since that would give $s_i\le40$. Also for any two sides
$$
s_i+s_j\ge 2N-m-56>2(l+20)
$$
by $2N-2m\ge98$ and $2l\le m$. Thus at most one low-rank side contributes a layer point. Together with the three sides we have at most four marks, with a containment whenever there are four. The classification gives rational coordinates.

### Third side of rank five

Call the two low-rank sides $i,j$. Now $\sum x_i\le l+36$, so
$$
s_i\ge 2N-2m-l-36,\qquad s_i+s_j\ge 2N-m-l-36.
$$
If side $i$ contains a weak layer, replace 36 by 35 in both bounds. This gives $s_i\ge39$, so the partner of the weak layer has at least 21 labels and is rational. Since $s_i\le l+18$,
$$
s_j\ge2N-m-2l-53>l+20.
$$
The strict inequality follows from $2N-m-3l\ge(3N+5)/4\ge74$. Thus both layers of $j$ are rational. Both extremes of the weak layer are covered because the rank-five side and all of side $j$ are handled. We need only two subspaces $H_i,H_j$ and one line $D\subseteq H_i$ with at most two marked points on it. First normalize these points and, if it is a point, $D\cap H_j$, on the line. Extend to $H_i$ by adjoining a basis of a complement of $D\cap H_j$ in $H_i\cap H_j$, then completing arbitrarily. This makes $H_i\cap H_j$ rational inside $H_i$. Extend once more using a complement of $H_i\cap H_j$ in $H_j$, then a complement of $H_i+H_j$ in the whole vector space. Here intersections and complements in the basis construction are taken on the underlying vector spaces.

In the absence of a weak layer, if $i$ has two nonrational layers then $s_i\le40$ and
$$
s_j\ge2N-m-l-76>l+20
$$
by $2N-2m\ge98$. Otherwise, unless the same argument applies with $i,j$ exchanged, there is at most one layer point per side. In all cases we have at most four marks, with a containment if there are four.

In every case select the three sides, all layers on low-rank sides and the indicated terminal supports of the weak layer if present. A comparison lies on a side and on a low-rank side lies in a single layer. The selected terminal sets cover every possible violation, so [simultaneous specialization](triangle.md#rational-specialization-and-supports) gives a rational configuration of size $N>L(6)$, a contradiction. $\square$

## A section with seventeen labels

Consider a rank-three side with at least fourteen labels at both extremes and at least seventeen in the middle. Either the side has a binary rational row, or all three levels project to a common doubled triangle in integral coordinates on the side, with $t$ as the third coordinate. In the latter case both extremes have at most eighteen labels.

To prove this, use the lattice of the normalized side and the section at $t=1$. Its interior contains no lattice point. Write $P$ for this closed section and $Q$ for the convex hull of the projected middle labels. The latter is two-dimensional by the line bound of nine. If $Q$ is a doubled unimodular triangle, then $P=Q$ since every edge of $Q$ has an interior lattice point.

Otherwise $Q$ has width one by the [planar classification](triangle.md#why-108-and-109-fail). In integral coordinates $x,y$ it lies between $y=0,1$, with at least eight labels on each line and nine on at least one of them. A line with at least three occupied sites supports $P$ because an intermediate site cannot be interior. If both lines support $P$, the integral widths in $y$ at the extreme levels are at least one each and their half-sum is at most one. They both equal one, and their interval mid-sum is $[0,1]$. An integral shear along $t$ gives a binary row on the entire side.

The remaining case has nine labels on $y=0$ and $P$ extends above $y=1$. Its section on $y=1$ must be exactly the occupied unit segment. Indeed at least two distinct sites are required, and an integral point strictly between the ends of this slice of $P$ would be interior. By translations and an integral shear of $x$ along $y$, take the occupied segments to be $[0,b]$ and $[0,1]$ respectively, $b\ge2$. Joining any point of $P$ above $y=1$ to the two lower endpoints shows that
$$
0\le x\le b-(b-1)y\qquad(y>1).
$$
The greatest $y$ is a half-integer, since $P$ is the convex hull of $Q$ and the half-sum of the two extreme hulls. It is either $3/2$ or $2$. At $2$ one has $b=2$ and the top point is $(0,2)$. At $3/2$ the two extreme $y$-widths sum to at most three, since their minima sum to at least zero and their maxima to three. Both widths are positive integers. In an extreme of width one the upper row has at least five labels by the line bound on the lower row. Thus it contains at least two distinct lattice points. The top segment of $P$ has length at least $1/2$ by taking the half-sum with a highest point of the other extreme. The displayed inequality forces $b=2$ and top segment $[0,1/2]$.

In either case the lines $x=0$ and $x+y=2$ support $P$. Each contains one of the points $(0,1),(1,1)$ in the interior of a segment joining a bottom endpoint to a top endpoint. Thus $P$ is contained in the doubled triangle cut out by those lines and $y\ge0$.

In both triangular cases extend the three integral barycentric numerators summing to two on the section to affine integer coordinates on the side lattice, possible since $t$ is primitive. Add multiples of $t-1$ to make their separate minima zero on the first extreme. All three are then nonnegative on the other extreme by taking midpoints. The constant sums on the two extremes are nonnegative integers adding to four. A sum at most one permits only three sites and twelve labels, so both sums are two. This gives the common projection, and [Kryeziu, Lemma 4.2](https://arxiv.org/pdf/2612.26343#page=15) gives the bound of eighteen. $\square$

With eighteen middle labels the same binary or triangular conclusion holds if each extreme has only ten or more labels, except that the two extreme triangles can now have numerator sums one and three. Indeed in the width-one case both lines have nine labels, so there is no overhang. A sum of zero is impossible by the site bound of four.

## Excluding 106 and 107 labels

**Theorem.** Under the hypotheses of the [triangle argument](triangle.md), $N\le105$.

It suffices to exclude $N=106,107$. Then $N-m\ge54$, $l\le26$ and $\sum x_i=2N-\sum s_i\ge2N-3m\ge55$.

**A small corner.** If $a_i\le9$, then $x_j+x_k\ge45$. Both are at least 19 and one exceeds 20, so $h_j=5$, $h_k\ge4$ after naming the sides. Some side must be nonterminal, hence $h_i\le3$. The other corners are large, for the same small-corner argument at either would force $h_i\ge4$. At the two large corners the [pairwise intersection argument](triangle.md#when-all-corners-have-at-least-ten-labels) gives $G_i\subset G_j$ and $\dim(G_i\cap G_k)\ge h_i+h_k-6$. The triple intersection is zero, so $h_i=2$ and $h_k=4$.

The interval of side $i$ at $t=1$ has length at most one. Both extreme widths are positive integers, so both are one and each extreme has at most eighteen labels. Hence $x_i\ge106-9-36-26-20=15$. The binary split on $i$ applies. Since $s_i\ge106-9-26-20=51$, both layers have at least 25 labels and are rational. The other sides are terminal. The marked subspaces are simultaneously rationalizable, giving a contradiction.

**Large corners and no rank-five side.** Necessarily the ranks are $4,h_B,h_C$ with $h_B,h_C\le3$, by the midpoint total and the triangle theorem. Write $A$ for the rank-four side. Both low-rank midpoints have at least seventeen labels. Every corner has at least $54-20-18=16$ labels, and $a_A\ge18$. Every side has at least $2(N-m)-56\ge52$ labels.

Each low-rank side is binary or projects to an aligned doubled triangle as in the section lemma. Binary layers here are rational by their sizes. If either low-rank midpoint has seventeen labels, $a_A\ge54-17-18=19$, making both low-rank sides binary, already excluded. We may take both low-rank midpoints to have eighteen labels.

For each triangular side consider the three sets cut out by vanishing of one barycentric numerator. Call these the edge planes. Each contains labels at both extreme levels because a doubled triangle with one edge absent has at most three sites. At the middle level all six sites occur by [Kryeziu, Lemma 4.2](https://arxiv.org/pdf/2612.26343#page=15). Thus the middle of the middle edge is a label and is representable with strictly positive weight on every label in its edge plane. Give small equal total weights to the two extreme levels, positive at each label, then represent the remaining mean in the interior of the middle edge. Hence the rational rows on this plane strictly increase over the restricted projection, and it is terminal. All comparisons with mean at $t=1$ are covered by these three planes, since the three nonnegative integral numerators of the mean sum to two.

In a single level of mass $n$ the sum of its three edge loads is at least $2n-12$ because only the three midpoint sites are counted once. Thus the sum over the three edge planes is at least $2s_i-36\ge68$. Two nonrational planes would give at most $20+20+26=66$, since the lifted affine rank on each plane is at most four. At most one extra point per triangular side needs marking.

If just one low-rank side is triangular the preceding four-subspace argument applies. If both are triangular, their annihilators are projective lines $D_B,D_C$, each with at most one marked point. The point $p_A$ for side $A$ together with these lines spans the full projective space, since $C_A\cap C_B\cap C_C=0$ by the [corner argument](triangle.md#when-all-corners-have-at-least-ten-labels). When the lines are skew, split a representative of $p_A$ into its components on the two underlying vector spaces. On each line make the nonzero component and its marked point rational by choosing a basis. If the lines intersect, $p_A$ lies outside their plane. Use an intersection vector and, on each line, a second vector making its mark rational, then adjoin $p_A$. The lines cannot coincide by the spanning condition. The corner common to $B,C$ is terminal since its coefficient space contains $C_B+C_C$ of dimension at least three. Its only possible mark is the intersection of the lines. The other extremes are covered by $A$. Simultaneous specialization again gives a contradiction.

**A rank-five side with large corners.** By the [earlier exclusions](triangle.md#a-related-exclusion-and-the-remaining-range) and the first theorem above we can name the ranks $h_A=5,h_B=2,h_C=3$. Side $B$ is binary, so $a_A\le18$. But $a_A\ge54-18-18=18$, forcing $a_A=x_B=x_C=18$. The layers on $B$ together carry $36+a_C\ge46$ labels. Both are terminal and at least one is rational. Side $C$ cannot be binary, so its eighteen middle labels occupy the six sites of a doubled triangle. Its two extreme sums are either both two, or one and three, as above.

Choose the three reference labels as in the triangle argument. The four-dimensional rational frame $G_A$ contains $G_B$ and $G_C$ by the two large corners on $A$. The line $G_B$ and plane $G_C$ have zero intersection. Work on the quotient $E=K^4/C_C$ of height coefficients. The binary row on $B$ gives a nonzero vector $f$ of $E$ in its rational structure from $G_A$. Normalize the row to the values zero and one.

As before the three edge planes on $C$ cover every comparison with mean $t=1$. Whenever a plane has labels at both extremes, it is terminal by the same mixing argument. If an extreme is missing, use just its middle edge as a terminal set, for in this plane a comparison at $t=1$ can then use only the middle level. On the middle edge the middle site is a positive mean of all labels and is itself a signed mean, giving the same strict gain. Each nonrational terminal set thus selected contributes a coefficient line in $E$, the line of its additional rational gain modulo $C_C$.

We claim that these lines and $Kf$ are simultaneously rationalizable in $E$. With at most two additional lines the claim follows by normalizing three projective points. We consider the case of three additional lines.

* If one extreme has numerator sum one, it must be the corner on $A$ of mass $a_B$, since the opposite corner has eighteen labels. All three sites of the small triangle are occupied and every edge has at least $10-4=6$ labels. If every edge plane also touches the other extreme, all its gain lines are rational in the frame from $G_A$. Indeed on the small triangle's edge the projected affine rank is one and the lifted rank at least three by the bound of four in dimension two. Restricting the residual rows to projected relations there has rank two. Since all heights on $A$ are rational in this frame, rational evaluation of the gain on those relations gives rational coefficients in $E$ by matrix inversion.
* In the same situation, if an edge is absent on the extreme of sum three, that extreme fits in a translated doubled triangle by subtracting one from the corresponding numerator. It is the eighteen-label corner shared by $B,C$. The binary reading splits this corner into two nines. In each nine every site of the translated doubled triangle has at most two labels and each edge at most four, since only one free coordinate remains after fixing the binary value. Counting the edges shows that the three midpoint loads must all be two and the three vertex loads all one. Indeed the total of the vertex loads is at most $12-9=3$, forcing equality on all midpoint and edge bounds. The two edges other than the missing one thus each have load eight across the two halves. The corresponding two middle edges have combined load at least $18-4=14$. Those two edge planes together have at least $16+14+12=42$ labels. One is rational, leaving at most two marks after all.
* Suppose both sums are two. The same two-nines count gives loads of two at each vertex and four at each midpoint on the corner shared by $B,C$. If an edge is absent on the corner on $A$, only three sites remain there. Each of the other two edges contains two of them, hence has load at least six. The count $16+14+12=42$ applies again.

It remains to compare three gains in the last case when all edges are present. At the corner shared by $B,C$, choose the nine labels on a rational layer of $B$. At each midpoint the difference of its two labels is a nonzero functional on $E$, since it annihilates $C_C$. These three differences annihilate $f$ and are rational multiples of one another. Indeed they lie in the same one-dimensional space over $K$, and rationality of the layer makes the kernel of its full evaluation matrix defined over $\mathbb Q$. Thus any proportionality among nonzero differences of columns is rational, by expressing the columns in a rational row basis. Call one of these differences $w$.

If one of the three gain lines equals $Kf$ there are at most three lines to normalize. Otherwise take actual rational readings for each of the three gains, with projected height coefficients $u_j\in E$. Each $w(u_j)$ is nonzero rational by the preceding proportionalities and evaluation on its own midpoint pair. Divide each reading by this number so $w(u_j)=1$. Now $u_j-u_k$ is a multiple of $f$. The two edges meet in a vertex carrying one label of each binary value. Their difference $d$ annihilates $C_C$ and can be ordered so that $d(f)=1$. Both readings give rational values on $d$. Therefore $u_j-u_k$ is a **rational** multiple of $f$. All the lines are rational in the basis $f,u_1$, proving the claim.

In dual projective space the marks on the line $D_C$ can consequently be made rational together with its intersection with the plane $H_B$, corresponding to $Kf$. There is at most one further point on $H_B$ from the nonrational layer of $B$. If this point lies off $D_C$, use it when extending the basis of $D_C$ into $H_B$, then complete a basis of the ambient space. The rank-five side is rational. The terminal layers of $B$ and side $A$ cover both extremes of $C$. This gives the required simultaneous specialization and the final contradiction. $\square$

## A small corner between two terminal sides of rank at least four

Suppose $i$ is the only corner of mass at most nine and $h_j,h_k\ge4$. Then the only remaining possibility has
$$
N=97,\quad m=48,\quad a_i=9,\quad x_j=x_k=20,\quad
(h_i,h_j,h_k)=(3,4,4),\qquad 10\le x_i\le16 .
$$
There must be four nonrational terminal supports at the middle section of $i$ with distinct marks.

Indeed $h_i\le3$ since otherwise all sides would be terminal. If $h_j=5$, the pairwise dimension argument at the two large corners gives $G_i\subset G_j$ and $\dim(G_i\cap G_k)\ge h_i+h_k-6$. Thus the zero triple intersection forces $h_i=2$ and $h_k=4$.

If $h_i=2$, its two extremes have positive integral widths and its middle interval has length at most one. Thus the extreme widths equal one and their interval mid-sum is the middle interval. It contains an integral point since $x_i\ge1$. This point must be an endpoint, so both endpoints are integral and the binary split applies. Since
$$
s_i\ge N-9-l-20,\qquad s_i-l\ge N-29-2l\ge20,
$$
both layers are terminal. At most one is nonrational since $s_i\ge44$. The side marks together with this optional layer mark are at most four with a containment if four. The specialization test excludes this case.

It remains that $h_i=3$ and $h_j=h_k=4$. Now $40\ge x_j+x_k\ge N-m-9\ge40$, forcing all displayed equalities. The two large corners have at most nineteen labels each by $a_s<x_s$, so $x_i=s_i-a_j-a_k\ge48-38=10$.

In the dual projective space the line for $i$ and the two points for $j,k$ span the full space. Indeed $C_i\cap C_j$ and $C_i\cap C_k$ are the scalar extensions of $G_i\cap G_j$ and $G_i\cap G_k$ by evaluation at the two large corners. These last two spaces meet trivially in $G_i$, whose rational basis stays independent over $K$ by the same evaluation. Thus $C_i\cap C_j\cap C_k=0$. The line and the two points therefore admit basis changes arbitrary on the line. If at most three distinct points were marked there by the [middle-section supports](triangle.md#rational-specialization-and-supports), they could all be made rational. The other two sides are terminal and cover both extremes. This would give the contradiction by specialization. Consequently four distinct points are required. With four supports the middle sites are among the four vertices of the section lattice hull, hence carry at most sixteen labels in total. $\square$

## Three complementary rank-three sides

Here is a further criterion applicable even when no side has a binary row. Assume all corners have at least ten labels, all sides have rank three, and the three coefficient planes $C_i\subset K^4$ are pairwise complementary. Use the selected terminal supports for the [middle section](triangle.md#rational-specialization-and-supports) of each side. Write $P_i$ for its normalized rational projection matrix including the constant row.

For each nonrational terminal support $F$ on side $i$, take its intersection $S$ with either extreme of this side. Consider the rank of the two residual rows of side $i$ on $\ker(P_i|_S)$, over $K$. This rank is independent of the complementary rows chosen. If it equals two at **both** extremes for every such $F$, rational descent follows. A sufficient condition on either intersection is that its projected sites are collinear and it carries at least five labels. Indeed rank at most one would give lifted dimension at most two.

To see this, identify the coefficient space with $V\oplus V$, where $V=K^2$, making the planes the two factors and the diagonal. This is possible since the third plane is the graph of an invertible map between the first two. Let $Q_i\subset V$ denote the rational two-dimensional spaces corresponding to $G_i$ in these identifications. Each spans $V$ over $K$. Identify the quotient by $C_i$ with $V$ by projection to the other factor or subtraction of the two factors. The restrictions of this quotient to the other two planes are the specified identifications up to signs.

Choose a rational-valued reading on $F$ independent modulo $P_i|_F$. Its height coefficient projects to a nonzero vector $v_F$ in the quotient. This vector spans the extra coefficient line $C_F/C_i$. At the extreme shared with side $j$, the two rational height readings from $G_j$ supply a basis for the residual rows since $C_i$ and $C_j$ are complementary. Evaluate on two rational relations of $P_i|_S$ giving a nonsingular two-by-two matrix. Both this matrix and the values of the chosen reading are rational. Matrix inversion shows that the **vector** $v_F$ belongs to $Q_j$. Evaluation at the other extreme gives $v_F\in Q_k$ as well.

If two different extra lines occur on one side, the other two rational spaces coincide because their intersection contains two independent vectors. Every extra line on any side is then spanned by a vector of this common rational space. If no side has two extra lines, there are at most three lines in $V$, admitting a common rational frame. Apply the same basis on both factors. All three planes and all terminal coefficient spaces are now rational. Each corner has full coefficient space, since it contains the two adjacent complementary planes. Selecting these rational corners, the three sides and the indicated terminal supports covers every comparison and proves the criterion. $\square$

## A further bound using the middle-nine lemma

**Theorem.** With the additional written input [MIDDLE_NINE.md](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/reflections-2026-12-16/lower16/MIDDLE_NINE.md) the population satisfies **$N\le103$**.

Use the [three-level consequence](tetrahedron.md#two-tests-on-lines) of that input. In affine dimension at most four a rational row taking values among $0,1,2$ with nine labels at $1$ allows at most nineteen labels in total. Indeed a restriction of mass at least twenty is terminal and specializes retaining the row. This applies also if a level is absent, since two levels each have capacity nine. On any side admitting a binary rational row, fixing its value leaves dimension at most four, and then fixing $t$ leaves dimension at most three. The reason is that the two rows are independent modulo constants. Thus
$$
x_i=18\implies s_i\le38,\qquad x_i=17\implies s_i\le l+19. \tag{2}
$$

### A check on rank-three sides of mass 52

Suppose one extreme has at least nineteen labels, the other has at least ten and the middle has at least ten. If the side has rank three and mass 52, the middle section gives **at most three maximal supports**.

Assume there are four. Then the middle has at most sixteen labels by the [section argument](triangle.md#rational-specialization-and-supports). Put the larger extreme at $t=0$. Its projected polygon has an interior lattice point in the section lattice. Otherwise the planar classification gives width one or a doubled triangle and the bounds of nine per line and eighteen per doubled triangle apply. In particular the whole side cannot have width one, since the binary row would split this extreme into two lines.

If the side projects further into a doubled triangle, consider the map from the three-dimensional rational projection to this triangle. On $t=0$ the map cannot be injective, by the same bound of eighteen. Hence $t$ factors through the triangle and the extreme lies over a line of at least three occupied triangle sites, since each site lifts to a line of capacity nine. This line is a side. The middle and opposite extreme must occupy the other two parallel levels in that order, leaving just one triangle site for the opposite extreme, impossible.

It remains to check the [bounded models](spatial.md#coordinates-and-covers). The plane $t=0$ must support the whole containing model, since the lattice point interior to the extreme polygon cannot be interior to the hollow model. A supporting plane at this point must contain the entire polygon. The coordinate $t$ is the primitive integral distance from this facet since all three levels occur. Here is a reproducible count from [the twelve arrays](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/2026-12-15/zakharov/solid/ten.json).

For each model take triples of noncollinear sites, form the cross product of the two differences and divide by the gcd of its entries. Keep the planes where all sites are on one side, orient the primitive normal inward, and retain distinct lists of distances only. Discard lists with fewer than $5,3,3$ sites on levels $0,1,2$ respectively. On each extreme compute a cover cost $b(S)$ recursively, starting at $4|S|$ and taking the minimum with $9+b(S\setminus D)$ for each line $D$ through two sites containing at least three. Each cost bounds the mass on that level. The resulting pairs of costs for the two extremes are shown below, with multiplicities in parentheses. Blank models have no surviving list.

| Model | Pairs of costs |
|---|---|
| 2 | $(17,12)$ (2), $(17,17)$ (2) |
| 3 | $(17,17)$ (6) |
| 4 | $(17,13)$ (4) |
| 8 | $(30,12)$ (4) |
| 10 | $(22,13)$ (3) |
| 11 | $(17,12)$ (2), $(21,9)$ (1) |
| 12 | $(21,13)$ (2), $(22,9)$ (1) |

Only model 8 allows an extreme total of at least $52-16=36$. It is $3\Delta_3$, so the three levels lie in triangles of numerator sums three, two, one. The first level has at least 24 labels and the last occupies all three of its sites.

We record the small count used here and below. On the first triangle repeat the [ten-site enumeration](tetrahedron.md#no-active-facet-can-have-deficiency-two-or-more) with the exact three- and four-entry patterns [(16) and (17)](https://arxiv.org/pdf/2612.26343#page=15) at every mass-nine line. Use the side lists $(i,a,b,j),(j,d,e,k),(k,f,g,i)$ and internal lists $(a,c,e),(b,c,f),(d,c,g)$, each entry from zero through four. The totals at masses $23,24,25$ are $1256,133,8$, with none higher. The minimum side loads at these masses are $5,6,8$ respectively. In each table of mass at least 24 each outer side has an occupied site in its first two positions and one in its last two. These tests use the original integral coordinates of the containing model.

Consequently at $t=1$ the true section contains a segment strictly straddling each doubled-triangle edge midpoint. Indeed take half-sums of the corresponding sides at the extremes, using both ends of the unit side on the last level. Any middle lattice point is a vertex or edge midpoint. Each midpoint is interior to a segment on its edge in the section, so its positive support contains the positive supports of any vertices of that edge lying in the section. An antichain of these three edges and three vertices has size at most three. This proves the check. $\square$

### The cases 104 and 105

Now suppose $N=104$ or $105$. Then $l\le26$, $N-m\ge53$, and $\sum x_i\ge54$. We use the following elementary facts about marked projective lines in three-space.

1. Two skew lines admit independent normalizations of up to three marked points each. With one extra ambient point and at most two marks per line, mark also its nonzero components in the direct sum, then rescale the bases to make its representative rational. For two intersecting lines, count their intersection as a mark on each. A further point outside their plane is a free basis vector.
2. Three lines spanning three-space, with one mark each, have simultaneous rational coordinates. For three skew lines, express the third as a diagonal in the splitting by the first two. The three marked points normalize in one common two-dimensional basis. If two lines are skew and the third meets both, mark the two intersections on the skew lines and rescale the two representatives separately to fit the third mark. If it meets only one, it is the graph of a rank-one map from that factor to the other. Normalize the first factor using its mark, the kernel and the projection of the graph mark. In the other factor normalize its mark and the image line. An overall rescaling of the second factor makes the map rational. A repeated line in a spanning triple leaves two skew lines. If every pair meets, three distinct spanning lines are concurrent and one extends the common vector by one vector on each line fitting its mark.

**All corners large, no rank-five side.** Each side has mass at least $2(N-m)-56\ge50$, so a binary side would have $x_i\le16$ by (2). If all ranks are at most three, the midpoint total forces $N=105$, $m=52$ and all three midpoints of mass eighteen. All three sides have rank three and mass 52, and all corners have mass seventeen. The earlier edge-plane calculation gives at most one mark per side. The three lines span by the zero triple intersection of the coefficient spaces. Fact 2 applies. Here every comparison, including at the extremes, is covered by the edge planes, since the common doubled-triangle coordinates are integral on the whole side and have sum two.

Otherwise take $h_A=4$, $h_B,h_C\le3$. The two low-rank midpoints have mass at least sixteen. If one has sixteen then the other has eighteen, with $a_A\ge53-16-18=19$. On the side with eighteen middle labels a binary reading is impossible by (2), and a doubled triangle on both extremes is impossible because of the nineteen-label extreme. Both extremes there have at least $53-20-18=15$, so the section lemma applies. We may therefore suppose both low-rank midpoints have at least seventeen labels. Both sides have rank three with aligned doubled triangles. The two midpoints cannot both have seventeen, since again $a_A\ge19$.

On a side with eighteen in the middle the three edge planes are terminal as before. For a side with seventeen in the middle we have $a_A\ge18$, hence exactly eighteen, and its other extreme has at least $53-20-17=16$ labels. The middle triangle lacks at most one site. If a middle edge lacks its midpoint, its two endpoints give a positive representation of the midpoint, which extends to the whole edge plane by mixing. A signed representation follows by adjusting a middle endpoint with a unit step from the eighteen-label extreme, which has every site. If the edge lacks an endpoint, the midpoint is occupied. In the sixteen-or-more extreme this edge cannot have just its other endpoint occupied. Otherwise the endpoint and the three sites off the edge would all have four labels, making one adjacent edge exceed nine. Thus the half-sum of the extreme edges extends strictly toward the missing endpoint from the midpoint, using the complete eighteen-label extreme. Together with the occupied middle endpoint this puts the midpoint in the relative interior of the projected edge plane hull. This last assertion follows also by the supporting-line test since the middle section segment straddles the midpoint and $t$ takes values on both sides. Hence these edge planes too are terminal.

The three edge planes have combined load at least $2s_i-36\ge64$, so at least one is rational. At most two marks remain on each line. The lines and the point for $A$ span three-space as before, so Fact 1 gives simultaneous specialization.

**All corners large, one rank-five side.** The ranks are again $(5,2,3)$ in order $A,B,C$. Since $a_A\le18$ we have $x_B+x_C\ge35$. Thus $x_B\ge17$ and $a_A\ge17$. The binary side has $s_B\ge17+17+10=44$, so (2) excludes $x_B=18$. Now $x_B=17$, $x_C=a_A=18$, and $s_B\ge45$. By (2) equality holds with $l=26$ and $a_C=10$. Hence $N=105$. Also $a_B\ge105-52-17-26=10$, and more precisely $s_A=N-a_A-x_B-x_C=52$ gives $a_B=52-a_C-x_A\ge16$. Hence $s_C\ge52$. Side $C$ has aligned triangles and at most one extra mark by the edge-plane calculation. Side $B$ has layers of at least nineteen each with at most one nonrational. Once again there are at most four subspaces with a containment when four. The terminal sets cover all comparisons.

**At least one small corner.** We may choose a small corner $i$ between sides $j,k$ with $h_j\le3$. Indeed if the two adjacent ranks at every small corner were at least four, there could only be one small corner, since otherwise all three sides would be terminal. The single-small-corner result above excludes this. Thus
$$
44\le N-m-9\le x_j+x_k\le18+l\le44.
$$
This forces $N=105$, $m=52$, $a_i=9$, $s_i=52$, $x_j=18$, $x_k=26$, $h_k=5$. Put $b=a_j$ and $r=a_k$. We have
$$
b+r+x_i=52,\qquad b\le17,\qquad 9\le r\le25,\qquad r\ge35-x_i.
$$
Indeed $b<x_j$, $r<x_k$ and $x_i\le26$. Side $j$ has full lifted dimension five since its eighteen middle labels have dimension four.

First suppose $h_i=5$. Then only $j$ needs further treatment. If $h_j=3$, the four-support alternative would give $x_j\le16$. Thus at most three additional marks are needed on the single line for $j$, and both extremes are covered. If $h_j=2$, its middle section is an interval of length at most one with two occupied integral points, each of mass nine. For either endpoint of this interval the comparison set consists of the middle site and, if available, sites on both extremes whose midpoint is this endpoint. There can be at most one matching site per extreme by the supporting-line property. The lifted dimension on the resulting set is at most four. By the middle-nine bound its total mass is at most nineteen. If both extremes contribute, activity on the three sites forces rational rank at least two, but need not by itself give terminality. We instead use the following interval count.

On the two extremes, of masses nine and $r\ge9$, let the widths in the other integral coordinate be $d_0,d_2$. These are nonnegative integers adding to at most two. If an extreme has width zero its single site carries at least nine, hence exactly nine. If the other extreme has width one or two, an endpoint of its interval pairs with the singleton at an integral middle endpoint, since the interval half-sum lies in the closed unit interval and has half-integral endpoints. The paired endpoint carries at most one by the middle-nine bound. At width two this holds at both ends. At width one the total on this other extreme is at most ten, and at width two at most eleven.

In all cases with $h_j=2$ the following direct argument suffices, including these small loads. A mixed comparison at $t=1$ lies on one of at most two lines just described, each containing a nine-label middle site. A line using both extremes has a rational projection of rank at least two. If its deficiency is at least two, its lifted rank is four and rational rank two. The section at $t=1$ in this full rational projection has length at most one, so the middle level contains at most two sites, each carrying at most four. This contradicts the nine labels. Hence such a line is terminal. A comparison using only a single middle site can be treated on that site alone when its line lacks an extreme. A nine-label site has affine dimension three, and its deficiency is at most one by [Kryeziu, Lemma 4.1 and its proof](https://arxiv.org/pdf/2612.26343#page=14). Together with side $j$ this gives at most three marked subspaces, so descent follows.

Now $h_i\le4$, hence $r\ge15$. We claim $h_j=3$ and its eighteen middle labels span a doubled triangle. Otherwise either $h_j=2$, or $h_j=3$ with a width-one middle polygon. In both cases write $y$ for an integral coordinate giving the middle levels $0,1$ of mass nine apiece. The full middle section stays between these values. In rank two this is the interval argument. In rank three it follows from the supporting lines with nine labels. The extreme of mass $r$ has positive $y$-width by the cap of nine on a line in the rank-three projection or at a site in rank two. If both widths are positive, the side is binary by the integral shear, which contradicts $s_j=27+r>38$ by (2). Otherwise the nine-label extreme has width zero. At width one or two on the large extreme the preceding endpoint argument applies unchanged, using the rational coordinates $(t,y)$ alone. Indeed each line of three sites in $(t,y)$ has lifted dimension at most four. It gives $r\le11$, again impossible.

The three edge planes of $j$ give at most three marks as in the eighteen-label proof, using the middle edge alone when an extreme is absent. The numerator sums are either two and two or one on the nine-label corner and three on the large corner. Both sides $i,j$ have full lifted dimension because their common corner has at least fifteen labels.

* If $h_i=4$ and $b\ge10$, the point for $i$ lies outside the line for $j$. Otherwise $C_j\subset C_i$, whence $G_j\subset G_i$ by evaluation at the large common corner. At the corner of mass $b$, $G_i\subset G_k$ since $k$ is rational. This contradicts the zero triple intersection. The point outside the line leaves the three marks free to normalize.
* If $h_i=4$ and $b\le9$, then $r\ge23$. At $h_i\le3$ and $b\le9$ we likewise have $r\ge25$, forcing $r=25$, $b=9$ and $x_i=18$. In either case the common corner of mass $r$ is rational by Proposition 4.3. Take a height basis making all its differences rational. Both $C_i,C_j$ are rational in this frame by evaluation on independent differences. On side $j$ the large extreme has numerator sum three and the small one sum one. Each edge of the large extreme carries at least five by the ten-site enumeration above, and each edge of the small one at least five by its nine labels on three sites of capacity four. Thus every selected edge plane has both extremes and its extra coefficient line is rational by evaluation on the large extreme, where projected relations have height rank two. If $h_i\le3$, the same reasoning applies on $i$ with $b=9$, by the identical width argument and the eighteen-label triangle. The common corner is rational and side $k$ covers the other extremes. All required coefficient spaces are rational together.
* Finally suppose $h_i\le3$ and $b\ge10$. If $h_i=2$, both extremes have positive width and side $i$ splits into two layers, necessarily rational by $s_i=52$. In particular $r\le18$, so $x_i=52-b-r\ge17$. This contradicts (2). If $h_i=3$, we have $G_i\subset G_k$ by evaluation at the corner of mass $b$. Hence $G_i\cap G_j=0$, and the two planes $C_i,C_j$ are complementary by evaluation at the large common corner. If $x_i\ge17$ there are at most three middle supports on $i$. Otherwise $r\ge52-17-16=19$ and $x_i\ge52-17-25=10$, so the rank-three check above gives the same conclusion. The two skew lines admit independent normalizations. The common corner is rational because its coefficient space contains the two complementary planes. Side $k$ covers the other extremes.

All cases give rational descent, completing the exclusion. $\square$
