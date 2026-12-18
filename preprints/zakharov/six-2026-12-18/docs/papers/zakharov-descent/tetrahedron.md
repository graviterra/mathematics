# The tetrahedral projection in dimension six has no failure above 135

The [large-exterior argument](tetrahedron2.md) improves the middle-nine bound here to 129.

[Descent](README.md) · [Spatial models and notation](spatial.md) · [Four subspaces](four.md)

**Claim.** In the setting of the spatial note, suppose the three rational coordinates take their values among the twenty nonnegative integer quadruples of sum three. If the algebraic array is admissible and $N>L(6)$, then $N\le135$.

This strengthens the earlier 160 in this model. Together with [the other spatial cases](spatial.md) it gives **135 for every possible failure of full rational projection dimension three**. It uses a written input from the mathematics repository, the [middle-nine lemma](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/reflections-2026-12-16/lower16/MIDDLE_NINE.md). The parts below using 84 as the complementary bound depend on that lemma. Its finite checks were replayed with assertions enabled. This note and that input have no new Lean verification.

## Two tests on lines

Write $p$ for the projected point and $u\in K^3$ for the height vector, with $K=\overline{\mathbb Q}$. Use the four coordinates on $p$ as homogeneous base rows. A site, line, or plane has capacity $9,33,L(5)$ respectively by the [lower-dimensional inputs](spatial.md#setting-and-inputs). A restriction is *terminal* if its deficiency, the excess of affine dimension over rational projection dimension, is at most one.

Use [Kryeziu, Proposition 4.3](https://arxiv.org/pdf/2612.26343#page=16) in affine dimension at most four. A line with at least 19 labels is terminal. With at least 21 it is rational, meaning its rational evaluation rows span the entire evaluation space. In the terminal case the [specialization argument](triangle.md#rational-specialization-and-supports) on a single set retains its rational rows and gives a rational hollow realization with the given line positions.

Consequently, for three equally spaced projected sites having **nine labels at the middle**, the endpoints together have at most ten. In fact, if their sum were at least eleven, both would be occupied, the line would be terminal and the resulting rational realization would violate the middle-nine lemma. We only apply this test to the three sites in question, even if a fourth is on the line.

## The complement of a facet

Assume $N\ge136$. Write $F_i$ for all labels with $p_i=0$. The sites outside $F_i$ are a translate by $e_i$ of $2\Delta_3$, the four vertices and six edge midpoints of a tetrahedron. They carry at most **84** labels. Indeed a midpoint with nine costs at least eight deficits at its endpoints, counting deficits from nine, giving at most 82. Otherwise the six midpoints each cost at least one deficit. Thus every $F_i$ has mass at least 52.

More precisely, if $|F_i|\le53$, the exterior has at least 83 labels. The four exterior vertices have capacity nine each, the six exterior midpoints have capacity eight each, and the accumulated shortfall from these capacities is at most one. All three radial lines through $3e_i$ have at least 21 labels on their exterior portions. They are rational and meet at a site whose differences span $K^3$, since at most four labels can span a plane. The same applies to the three lines joining pairs of the other exterior vertices. By [transport of rationality on lines](spatial.md#rationality-from-lines), use one height basis and subtract a single affine function of $p$ interpolating one label at each exterior vertex. The heights are now rational throughout the exterior and at **every occupied original corner** of $F_i$, by continuing the radial lines.

There are two further consequences.

* If the three corners of $F_i$ are occupied and one has at least five labels, any extra rational reading there of the form $f(p)+c\cdot u$ on $F_i$, with $c\ne0$, would yield an extra global rational row. Indeed differences at that large corner force $c\in\mathbb Q^3$, and the three corners force $f$ to be rational on the facet. So $c\cdot u$ is rational on the whole array, impossible for the full rational projection.
* At least two of the three corners of $F_i$ have mass at most three. Indeed on each radial line the three exterior populations in order **starting next to the facet** have capacities $9,8,9$. On at least two lines the nearest site has nine, the next at least seven, so the middle-nine test including the original corner gives at most three there. When $|F_i|=52$, all exterior capacities are attained and **each** original corner carries at most two.

## No active facet can have deficiency two or more

Here active means that a strictly positive average on the entire facet and a signed integral combination of sum one agree on its projected coordinates. A facet with 52 labels spans its projected plane, and some site has at least five labels. Thus its lifted affine dimension is five. Activity forces its local rational projection dimension to be at least three. For a nonterminal active facet that dimension is exactly three.

Suppose $F$ is such a facet. Its local rational projection $P$ has two remaining free coordinates. It maps affinely onto the occupied sites in $3\Delta_2$ of the original facet. At any point of $P$ there are at most four labels and on any line at most nine. The convex hull of $P$ is hollow in its generated affine lattice. We apply the same [three-dimensional classification](spatial.md#coordinates-and-covers) as in the spatial note. There are at least thirteen distinct projected points, so the small cases do not arise.

**Width one.** Each of the two layers maps injectively to the original facet plane. Otherwise their images lie on two parallel lines, or fewer, giving a nonconstant binary affine reading on the original sites, contrary to activity. On each layer the original triangle of ten sites therefore has cap four per site and nine per line. We record the following elementary count, also used below.

> Such a layer has at most 26 labels. At 26 its six noncorner boundary sites all have four labels and its center is occupied.

For reproducibility take the sites in cyclic order on each side. Let the three sides have lists of masses $(i,a,b,j),(j,d,e,k),(k,f,g,i)$, with center $c$. The three internal lines have lists $(a,c,e),(b,c,f),(d,c,g)$. Test each list for sum at most nine, requiring the position-weighted sum divisible by three at nine by [Kryeziu, Lemma 4.1](https://arxiv.org/pdf/2612.26343#page=14). Enumerate $c,a,b,d,e,f,g$ from zero through four, rejecting by the three internal lines before looping over $i,j,k$ from zero through four. At masses $23,24,25,26$ the numbers of tables are $2003,286,36,3$, respectively, with none higher. At 26 the three tables have $c=1$, the six stated fours and one corner of mass one. In that case each inner line would have profile 414, excluded by (16) of the same lemma. With the exact patterns (16) and (17) throughout, the counts at masses 23, 24, 25 are 1256, 133, 8. Thus two layers cost at most 50.

**Doubled triangle.** If $P$ has a projection into $2\Delta_2$, each of the six sites carries at most nine since it lifts to a line in $P$. For mass at least 52 the combined deficit is at most two. Each midpoint must carry at most eight by the middle-nine test applied to the three sites of that side.

For this test the three sites lift to a plane in $P$, with **two** further free coordinates, so their actual affine dimension is at most **four**. Their equally spaced parameter is a rational row. Proposition 4.3 and the same terminal specialization therefore apply exactly as before. The three midpoint deficits contradict the bound of two.

### Bounded models

Use the ordered arrays in [ten.json](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/2026-12-15/zakharov/solid/ten.json), with models starting at one and sites at zero. Each parenthesized list is collinear and costs nine. Singletons cost four. Each site occurs at least the indicated number of times. These certificates use only the coordinates of the arrays and can be checked by subtraction.

| Model | Multiplicity | Cost | Lines and singletons |
|---|---:|---:|---|
| 1 | 1 | 35 | (0,7,11,13) (1,2,3,4) (5,8,10,12) 6 9 |
| 2 | 1 | 44 | (0,6,10) (1,2,3) (4,9,12) (8,11,13) 5 7 |
| 3 | 1 | 44 | (0,5,10) (1,7,13) (3,6,9) (4,8,12) 2 11 |
| 4 | 1 | 51 | (0,4,10,15,17) (3,9,14) (7,8,10,12,13) 1 2 5 6 11 16 |
| 5 | 1 | 34 | (1,7,9) (5,6,8) 0 2 3 4 |
| 6 | 1 | 39 | (0,5,10,13) (1,2,3,4) (7,8,10,12) 6 9 11 |
| 7 | 1 | 36 | (0,4,8) (1,3,5) (2,6,11) (7,9,10) |
| 9 | 1 | 42 | (1,3,5,6) (7,8,9,10) 0 2 4 11 12 13 |
| 10 | 2 | 107 | (0,3,5,7,8) (0,9,15,19,21) (1,4,6) (1,10,16) (2,10,15) (2,12,18) (3,11,17,20) (6,12,16) (7,13,17,19) (8,14,18,20,21) (9,11,13,14) 4 5 |
| 11 | 1 | 51 | (0,1,7,14,17) (3,5,6) (7,9,11,12,13) 2 4 8 10 15 16 |
| 12 | 2 | 101 | (0,7,12,16,19,21,22) twice, (1,8,13,17) twice, (2,4,5) (2,10,15) (3,9,14,18,20) twice, (5,11,15) 4 6 6 10 11 |

Only models 8 and 10 can reach 52.

### Model 10 within a facet

The cover gives $|F|\le53$. In the coordinates of this model $z=1$ contains a doubled triangle with at most 18 labels by [Kryeziu, Lemma 4.2](https://arxiv.org/pdf/2612.26343#page=15) using the point, line and nine-label tests. The apex costs four. Thus the ground plane $z=0$ has at least 30. If the map to the original facet is injective on this plane the ten-site count above gives at most 26. Otherwise its image is a line. At least four distinct sites are necessary there by the original cap nine. Four collinear sites of $3\Delta_2$ constitute a complete side. At least one endpoint has mass at most three by the complementary count, so the side has at most 30. For $|F|=53$ we needed 31. For $|F|=52$ both endpoints have mass at most two, again impossible.

### Model 8 within a facet

This time $P$ lies in another $3\Delta_3$, with its own point and line caps four and nine. The following finite calculation gives the needed details. Use $a_i$ for corner masses, $d_i$ for masses at $\mathbf 1-e_i$, and $B_{ji}$ for masses at $2e_i+e_j$, $i\ne j$. Sort $d$ into nondecreasing order by permuting indices. Do not identify ties. The six outer lines have mass lists
$$
(a_i,B_{ji},B_{ij},a_j)\qquad(i<j).
$$
The twelve inner lines have lists $(B_{ji},d_l,B_{jk})$ for fixed $j$, $i<k$ different from $j$, and $l$ the fourth index. Each site occurs three times. The cost of a line is nine minus its mass. Reject a negative cost. At zero cost the exact test uses the necessary patterns [(16) and (17) in Kryeziu](https://arxiv.org/pdf/2612.26343#page=15), rejecting the other cases. The three-entry patterns are 144, 333, 441. The four-entry patterns are 0144, 0333, 0441, 1224, 1332, 1413, 2142, 2223, 3033 and their reversals.

Here are full enumeration instructions. Each entry ranges from zero to four.

1. For each sorted $d$, form the list of possible triples in each row $B_j$, skipping $i=j$. Charge its three inner lines. Discard failed tests and costs above six.
2. Choose the four rows in order, discarding cumulative cost above six and opposite pairs of entries summing to more than nine.
3. Append $a_i$ in order. Charge each outer line when both its endpoints have been chosen. Discard failed tests and cumulative costs above six. At the end the total cost is $162-3|F|$, so this enumerates exactly the requested tables.

The following table records an intermediate count. Keep (17) on the four-entry lines. On the three-entry lines first require only the coordinate-sum congruence at nine, which allows the additional pattern 414. This gives 162 tables.

| Mass | No site of mass four | 10 full sites | 11 full sites | 12 full sites |
|---|---:|---:|---:|---:|
| 52 | 83 | 6 | 60 | 5 |
| 53 | 4 | 0 | 0 | 4 |

Applying (16) removes all 75 tables outside the first column and none in it. The exact test leaves **83 at 52 and four at 53**, with none larger. In each survivor every noncorner site occurs, at least three corners occur, every outer line has mass at least seven, and at 53 all corners occur. These extra checks are made on the same final tables.

Consider the affine map from this model to the original $3\Delta_2$. Each coordinate difference of its values at consecutive sites on a tetrahedral edge is integral, since the two intermediate sites are occupied. Hence the four corner images are integral and pairwise congruent modulo three. Among the occupied corners at least two images differ, since the map has rank two and at most one corner is absent. Distinct congruent triples in $3\Delta_2$ are corners. If a corner is absent, its image also has nonnegative coordinates. Indeed for each coordinate choose an occupied corner whose image has zero there. The site two thirds of the way from the absent corner to this occupied one has nonnegative image, giving the assertion. All four images are therefore corners and the rank forces exactly one pair to merge.

A whole outer line consequently maps to one original corner, giving it at least seven labels. At mass 52 this contradicts the corner cap two. At 53 all three original corners occur, one large, and activity gives an extra rational reading on the facet. The complementary rationality argument rules this out as well.

This proves that every active facet is terminal.

## Inactive facets

On a facet the only integral mean away from its three edges is its centroid $q=(1,1,1)$ in the three surviving coordinates. A positive representation on all sites is equivalent to interior membership, and a signed representation to membership in the generated affine lattice.

An inactive facet has six or seven occupied sites. At least six are needed for 52 labels. For the upper bound, enumerate the $\binom{10}{7}=120$ choices of seven sites. Delete the last coordinate and take the gcd of the absolute determinants of triples of homogeneous columns. It is one for every choice, giving the full lattice. Test whether a line through $q$ and a chosen point other than $q$ has all the chosen points weakly on one side, by signs of determinants against the line. Precisely the three choices $p_j\le1$ pass. This suffices since a separating line through $q$ can be rotated until it meets another site. Larger sets are active by inclusion of a seven-site set with $q$ in its interior.

At most one facet is inactive. At most four of the twenty sites can be empty, since five empty sites leave capacity 135. In a seven-site inactive facet the missing sites are one corner $3e_j$ and the two neighboring sites $2e_j+e_k$ within that facet. At most two lie on any common edge. Two such facets would have to share two missing sites, forcing the same corner $j$. This deletes that corner and all three neighbors, leaving $p_j\le1$ globally. Two layers give $N\le2L(5)\le L(6)$, impossible. A six-site and a seven-site inactive facet would require three shared missing sites. Two six-site inactive facets would have to share all four missing sites, the whole common edge. The remaining six positions within either facet form a translate of $2\Delta_2$. At mass at least 52 every midpoint would have at most eight by the middle-nine test and the endpoint masses, already a contradiction.

Suppose $F_i$ is inactive. The three active facets cover its edge comparisons. If a comparison at $q$ uses more than one site, $q$ has a signed representation and must be on the boundary of the occupied hull. All positive representations are then on one supporting line. The only lines with $q$ strictly between two triangle sites are $p_j=1$ for $j\ne i$. Off this line the occupied sites are either in $p_j=0$ with capacity 33, or in the three sites with $p_j\ge2$ with capacity 27. The line has at least 19 labels, hence is terminal, and both endpoints are occupied. It covers the single-site comparisons at $q$ as well. If no comparison at $q$ uses more than one site, place the labels there independently in a rational hollow three-dimensional set of the required size at most nine.

## Why the terminal restrictions fit together

Every comparison projects to a nonnegative integer quadruple of sum three, hence lies in a facet. We have reduced all tests to four terminal facets, or three terminal facets and possibly one terminal line. On each of these sets there is a site with at least five labels, so within-site differences span the height space $K^3$.

For each such set $J$, let $G_J$ consist of forms $c\in(K^3)^*$ such that $c\cdot u+f(p)$ is rational-valued on $J$ for some affine correction $f$ over $K$. This rational vector space has dimension $3-e_J$ and any rational basis is independent over $K$. Indeed, evaluating the heights on rational base relations gives rank three over $K$. Its composition with $c$ is a rational functional on these relations precisely when $c\in G_J$, by extending the functional and subtracting a base row. Evaluation on relations is injective on the forms $c$, so rational independence gives independence over $K$. The dimension follows by subtracting the restricted base rank from the rational row rank. The $K$-span of $G_J$ is the coefficient space of [terminal specialization](triangle.md#rational-specialization-and-supports).

The proper coefficient spaces are planes in the three-dimensional dual height space. A common change of basis makes them all rational unless there are four distinct planes through one line. Indeed, in the projective plane of their normals three noncollinear points can be sent to the coordinate points. Diagonal rescaling makes every nonzero entry of a fourth representative one. At most three collinear points can also be normalized over the rationals. Simultaneous rational coordinates yield rational descent by terminal specialization, contradicting $N>L(6)$.

It remains to exclude four distinct planes sharing a line $\Lambda$. Say two sets are linked when the height matrix on rational base relations of their intersection has rank three over $K$. On a link the two coefficient planes, evaluated on these relations, have rational bases. Their intersection thus has a nonzero rational vector. Pull it back by the injective evaluation map. This gives the same nonzero element of $\Lambda$ in both rational spaces $G_J$. Each $G_J\cap\Lambda$ has rational dimension at most one by the independence observation above. Along a connected graph of links these rational lines coincide.

First consider four facets. Every common edge with at least ten labels gives a link. Indeed if the height rank on base relations were at most two, the lifted affine dimension would be at most three, allowing at most nine labels. Such an edge also has two distinct occupied sites. At most one edge can have fewer than ten labels, since two such edges would cost at least $27+27-9=45$ deficits out of 180. Thus the link graph contains the complete graph minus at most one edge.

Choose $0\ne c\in\Lambda$ common to all four $G_J$. Modulo $\mathbb Q$ the values of $c\cdot u$ on each facet agree with an affine function of the base taking values in the rational vector space $K/\mathbb Q$. Two functions agree on their entire common edge when there are two distinct occupied sites there. At each original corner the three incident facets are connected by these agreements, even when one edge is missing. Their predictions at that corner agree. The four predictions extend to one affine function on the tetrahedron, agreeing with every facet by its three corner values. Lift the four values to $K$ and subtract the resulting affine function. This gives a new globally rational reading with nonzero height coefficient, impossible for the full rational projection.

Finally suppose there are three facets and one line in the inactive facet $F_i$. The three facets still have a connected graph of links. The line links to at least one of them because its two extreme sites together have at least $19-9=10$ labels, so one has at least five. The same $c$ thus belongs to all four rational spaces. All three edges shared by the three active facets have at least two occupied sites. Indeed outside $F_i$ there are at least $136-7\cdot9=73$ labels on ten possible sites. At most one is empty, and each shared edge has three positions outside $F_i$. The three affine functions therefore agree on their common edges and define consistent values at all four tetrahedral corners. The resulting global function also agrees with the line's function, by its two occupied endpoints in the active facets. This again gives an extra global rational reading.

This proves the claimed exclusion of $N\ge136$. $\square$

## A bound independent of the middle-nine lemma

Even omitting that written input, **$N\le144$**. Indeed assume $N\ge145$. The ten sites outside a facet cost at most 90, so every facet has at least 55 labels. The local nonterminal alternative for an active facet is impossible directly. Width one costs at most 50, a doubled triangle at most $6\cdot9=54$, the listed covers at most 53, and model 8 at most $18\cdot9/3=54$ by summing the eighteen lines. Thus there is no need for either the three-level test or the arguments about nearly saturated exteriors.

At most three original sites are empty. A six-site facet is impossible, and distinct seven-site inactive facets would have to share three missing sites, contrary to the seven-site calculation. In the single inactive facet case the supporting line, if needed, has at least $55-33=22$ labels. The terminal argument applies unchanged, since the number of missing labels from the original capacity 180 is even smaller. The other spatial models and the planar quotient in [the spatial argument](spatial.md) also satisfy this weaker bound without the middle-nine lemma.
