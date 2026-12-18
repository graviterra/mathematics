# A doubled triangle below a rank-four projection costs at most 105

[Triangle notation and specialization](triangle.md) · [Three-level cuts](triangle3.md#three-level-cuts-of-the-bounded-models) · [The rank-three quotient](quotient3.md)

**Theorem.** Suppose an admissible algebraic array of affine dimension six has full rational projection of dimension four, and two independent rational affine readings modulo constants map the labels into the lattice sites of the doubled unimodular triangle. If its size $N$ exceeds $L(6)$ then $N\le105$.

The proof uses the written [middle-nine input](triangle2.md#a-further-bound-using-the-middle-nine-lemma). It allows arbitrarily many maximal comparison supports in the original projection. It does require the further triangle projection. The counts below have no Lean verification.

## Counts and common coordinates

Suppose $N\ge106$. Write $X=L(4)$, $Y=L(5)$, $m=\lfloor(N-1)/2\rfloor$, $l=\lfloor m/2\rfloor$. Thus $Y\le m$ and $X\le l$. On the triangle let $a_i$ be a corner mass, $x_i$ the opposite midpoint mass and $s_i=a_j+a_k+x_i$ the mass on the opposite side. Use the [triangle bounds](triangle.md#counts-and-the-middle-section)
$$
 1\le a_i<x_i\le X,\qquad s_i\le Y,\qquad
 a_i+x_j+x_k\ge N-m,\qquad
 N-m\ge54,\qquad N-m-l\ge28.
$$
Here the third inequality uses the complement of side $i$. The triangle is a specified rational projection. The bounds on six-site occupation and on the middle sections in that argument use only those two readings.

Use the four-dimensional full rational projection $P$, with the constant row understood, and write $H$ for the two remaining rows. Every side projects in $P$ to dimension at most three. A corner of mass at least ten has lifted dimension four, since dimension three costs nine. Its projection in $P$ therefore spans a plane and the two heights have rank two on its projected relations. Each side through it has lifted dimension five and projected dimension three.

Call a side terminal if its deficiency is at most one. For a side of full rational rank $h_i$ (affine dimension), we have
$$
 h_i\le3\implies x_i\le18,\qquad h_i=4\implies x_i\le20.
$$
Three terminal sides suffice for [rational specialization](triangle.md#rational-specialization-and-supports). Indeed a comparison on the triangle belongs to a side, and with the two heights $H$ each terminal side requires at most one projective direction. At most three directions admit simultaneous rational coordinates. If $a_i\le9$ then both $x_j,x_k\ge N-m-l-9\ge19$, so both incident sides are terminal. Thus at most one corner is this small. Every side has lifted dimension five and projected dimension three. In particular every nonterminal side has $h_i=3$, and its full rational projection is the restriction of $P$.

We refer to a direction needed for terminal specialization as a mark. A rational restriction requires no mark. The following observation will be used repeatedly. If a rational restriction contains two projected relations with independent height images, use these images as a basis for the heights. The height images of **all** rational projected relations on this restriction are then rational in this basis. Indeed in a rational basis of its column space the kernel of projection is rational and these two vectors form a basis of that kernel. Any further terminal restriction containing two such known independent images has rational mark in the same frame, by evaluating its additional rational reading on the two relations. In particular three labels at one projected site or five labels on a projected line give height rank two on their projected relations, by the caps two and four in dimensions one and two. The same holds for ten labels on a projected plane.

## Tests on a nonterminal side

Use integral coordinates on its normalized rank-three projection, with $t=0,1,2$ for the triangle levels. The site and line caps are four and nine. A projected plane lifts to dimension at most four, so 19 labels there imply terminality and 21 imply rationality by the [rank-four bound](triangle.md#algebraic-formulation). A comparison with $t$-mean zero or two belongs to an extreme corner. For mean one use the [middle supports](triangle.md#rational-specialization-and-supports), taking maximal positive supports of lattice means which admit signed representations on those supports. Each mixed one is terminal, since it must gain a rational reading over $P$. There are at most four. At four the middle sites form a quadrilateral, the four supports have disjoint middle labels and the middle mass is at most sixteen. Each such support uses a middle label because the signed total of $t$ is odd.

Here are some ways to reduce the marks.

* With a binary rational reading the two layers have lifted dimension at most four. If the side mass is at least 44, at least one layer is rational. The other costs at most two marks for the middle tests. Indeed if nonterminal, its full rational projection is the restriction of $P$ and has dimension at most two. When all three $t$-levels occur the dimension is two, and the middle interval gives at most two terminal supports. In this use of the binary test both extreme corners have mass at least ten. Both therefore meet both layers, since the reading cannot be constant on an extreme spanning the plane $t=0$ or $t=2$ without being affine in $t$ alone. A layer missing the middle needs no middle test.
* If the rank-three projection has a further doubled-triangle quotient and the side mass is at least 45, its three edge planes are terminal and at least one is rational. Each of the six quotient sites costs nine, and a midpoint of nine limits its edge to nineteen by middle-nine. An edge of at most eighteen would force three nines off it, so two incident midpoints of nine force the other two vertices to cost at most one apiece. This is impossible. If all three edges cost at most twenty, their sum is at most sixty. The sum is also at least $2\cdot45-27=63$. This gives at most two marks, covering the entire side. At mass at least 48 every edge costs at least 21, leaving no marks.
* With neither projection, use the [bounded-model cuts](triangle3.md#three-level-cuts-of-the-bounded-models) whenever each level has at least ten labels and the side has at least 45. The same list works here although $l$ may exceed 25. In the filtering step replacing an extreme bound above 25 by 25 cannot lower the sum below 45, as the other two bounds are at least ten each. Thus only models 8, 10 and 12 remain. The first has the three triangles of numerator sums $1,2,3$ (type T), with smaller extreme at most twelve. The latter two (type Z) have smaller extreme at most thirteen, at most twelve when the middle has eighteen. They need at most two marks at the middle by the cited argument. In fact they cost at most $X+22$, using the plane $z=0$, the eighteen on $z=1$ and the apex. The cut list also applies with a smaller middle population when there are four maximal middle supports and both extremes have at least ten labels. Four middle sites in quadrilateral position make the middle level noncollinear with cover bound at least sixteen, which suffices for that enumeration.

## Two nonterminal sides

Suppose B and C are nonterminal. All corners have mass at least ten. We have
$$
 a_A\ge N-m-36\ge18,\qquad
 s_B+s_C=N+a_A-x_A\ge N+a_A-l.
$$
Neither side can have a binary reading. It would split the common corner into parts of at most nine, so $a_A=18$ and both middles have eighteen. The two binary layers on such a side then each have nine in the middle and cost at most nineteen by middle-nine. This is impossible since the side has at least $18+10+18$.

By the [uniform nonbinary bound](quotient3.md#a-uniform-bound-of-50), both sides cost at most 50. For $N\ge109$ the displayed sum exceeds 100. For $106\le N\le108$ we have $l=26$, $a_A\le20$, and both sides have at least 48. Also $x_A\ge N+a_A-100\ge24$, so A is rational. A second doubled-triangle quotient on B or C would give three rational edge planes on that side. This would make the whole side rational, as follows. Each vertex mass is at least three, and at least two vertex masses are at least five since $4+4+4\cdot9<48$. The three planes have one common height frame by transport across the two large vertex lines. Modulo $\mathbb Q^2$ the heights are affine functions of $P$ on each plane. Extend across two planes agreeing at a large vertex, where the occupied points span the entire common line. The third plane agrees at both its vertices, at least one large, so agrees on its entire span. A global affine correction on the side now makes the heights rational, contrary to $h_i=3$.

Type Z costs at most $26+22=48$, and in either T or Z the smaller extreme plus the middle costs at most 30. Therefore
$$
 N+a_A-26\le s_B+s_C\le2a_A+60,
$$
forcing $a_A\ge N-86$. Since $a_A\le126-N$, we obtain $N=106$, $a_A=20$, $s_B=s_C=50$. Both sides are T with levels of masses $12,18,20$ in order of numerator sums. Their small triangles are on A, which supplies a rational height frame.

On each T side all three large edges are present. Otherwise subtract one from the absent-edge numerator to put the twenty labels in a translated doubled triangle, which costs at most eighteen by the [planar bound](triangle.md#algebraic-formulation). All six middle sites occur at eighteen by the [middle profiles](triangle3.md#the-exceptional-side-of-mass-44). Thus each middle edge midpoint has the whole corresponding edge plane as its positive support. Mix small equal weights from the extreme levels into a representation on the middle edge, absorbing the displacement with the two middle endpoints. The midpoint itself gives a signed representation. These terminal planes cover the middle tests, and their marks are rational in A's frame by evaluation on the small edges, each with eight labels.

The three planes together count at least $24+24+16=64$ labels with repetition. The middle contributes eighteen plus its vertex masses, at least six by the same profiles. The large triangle has just one possible interior site. Hence some plane is rational. Its large edge has at least five labels, since a middle edge of nine limits the plane to nineteen and otherwise the small and middle edges cost at most sixteen together. This rational plane supplies two independent rational height images on the common corner $a_A$. That corner is terminal by its twenty labels, so its mark is rational in A's frame as well. We can now specialize on A, both sets of edge planes and the common corner. This excludes two nonterminal sides.

## A single nonterminal side

Write C for that side and order $h_A\ge h_B\ge4$. Put $r=x_C\le18$, so $a_C\le17$. Both $a_A,a_B\ge N-m-l-r\ge10$.

**Two rational sides.** If $a_C\ge10$, A and B have a common rational height frame by their intersection. Their affine corrections can be chosen simultaneously, since they agree modulo rational values on the full common projected plane. Explicitly, interpolate a rational affine difference on this plane, adjust one correction, and extend from the two three-flats to their four-dimensional span. For up to three middle supports on C use ordinary simultaneous specialization. With four use the [fixed-data lemma](triangle.md#fixing-rational-data-on-part-of-a-support) separately on each, retaining the now rational extreme labels and using disjointness on the middle.

If $a_C\le9$, then $s_C\ge N-9-2l\ge45$. We only need to deal with four middle supports, so $r\le16$. The preceding tests leave only T. Its small extreme has at most twelve, whereas both have at least $28-r$. Thus $r=16$ and each of the four occupied middle sites is full. At least one of these sites is a vertex of the doubled triangle since only three nonvertex sites exist. Its positive support uses either no extremes or just one projected site from each extreme, since the other two numerators must vanish throughout. This site needs no mark, by a private square or the [private segment construction](triangle3.md#removing-a-private-segment). With at most three remaining marks specialization suffices.

**Two sides of rank four.** We have $s_C\ge N-57\ge49$, $a_A,a_B\ge N-m-38\ge16$ and $r>a_C\ge N-m-40\ge14$. In a binary split each layer has at least $N-57-l\ge23$, so is rational. A second triangle quotient likewise has rational edge planes. The T and Z cuts are impossible by the extreme populations. Hence at most the two marks from A and B are required.

**One rational side and one of rank four.** Set $b=a_B$, $n=a_A$. Now
$$
 b+r\ge N-m-l\ge28,\quad n+r\ge N-m-20\ge34,\quad
 b\ge10,\quad n\ge16,\quad s_C=b+r+n\ge44.
$$
If $a_C\le9$, then $s_C\ge N-9-l-20\ge51$. The nonbinary bound gives a binary split with both layers rational since $N-29-2l\ge25$. Hence assume $a_C\ge10$. The single mark of B is rational in A's frame by evaluation at their common corner.

A binary split on C needs at most two marks. At $s_C\ge45$ the second triangle quotient and type Z also need at most two. Type T is considered below. The only lower case is $s_C=44$, forcing $(b,r,n)=(10,18,16)$. With eighteen in the middle its projected polygon is either width one or the doubled triangle. In width one each occupied row has nine labels, hence at least three sites, so both rows support the whole middle section. Both extremes have positive integral width in this direction since each spans a plane. Their widths add to at most two by taking half-sums. Thus both widths are one and an integral shear along $t$ gives a binary reading. In the doubled triangle all three sides support the middle section because each contains an intermediate lattice site. Extend the [barycentric numerators](triangle2.md#a-section-with-seventeen-labels) to the extremes. Their sums are positive integers adding to four, and a sum of one can only occur on the smaller extreme. This gives T or the aligned triangles $2,2,2$.

## The last triangle tests

In T write the smaller triangle first. Its mass is $b$ and it belongs to A. If all three large edges occur and $b\ge11$, every needed middle mark is rational in A's frame. Indeed every mixed support using the extremes reaches a small site, each of which carries at least three. A support confined to the middle and using several sites necessarily has mean an edge midpoint and includes both endpoints. Its positive support then extends to both extremes by the mixing argument above. A remaining isolated fiber may be replaced by a square. When $b=10$ we have $r=18$ and all middle endpoints and midpoints occur, so every edge plane is terminal and detected on its small edge of mass at least six. These marks together with B's are simultaneously rational.

If a large edge is absent, one of the two other edge planes is rational by the short test below. That plane covers two of the three middle vertices and their midpoint. Of the remaining three possible means, one is the midpoint on the absent edge. A positive support there cannot use the extremes. If it uses several middle sites it includes the remaining vertex and covers its tests, leaving at most two marks in total. Otherwise that midpoint fiber either belongs to another retained support or can be filled privately. This again costs at most two marks.

Finally in $2,2,2$ one edge plane is rational by the same test below. On each remaining edge plane use the terminal positive support of the middle midpoint. It includes the two vertices and consequently covers all tests with those means. The midpoint itself supplies the signed representation. This leaves at most two marks.

### Reproduction of the small counts

An ordered doubled triangle has three vertices $2e_i$ followed by the three opposite midpoints $\mathbf1-e_i$. Enumerate loads zero to four, checking each edge in its geometric order. For every equally spaced triple used here require sum at most nine and at nine one of $144,333,441$ by the [three-site test](tetrahedron.md#model-8-within-a-facet). The numbers of doubled-triangle tables at masses $10,16,17,18$ are respectively $1425,210,66,8$.

* In T permute the absent edge to numerator one equal to zero. The large sites are now the doubled triangle translated by $e_1$. Use all $10\le b\le12$, $28-b\le r\le18$, $34-r\le n\le18$. List every ordered triple of small loads at $e_i$ with sum $b$, and every ordered doubled-triangle table of mass $r$ or $n$ for the other two levels. For each edge plane with numerator two or three zero, require total at most twenty, reduced to nineteen when its middle edge has nine. Only six tables of masses $(10,18,16)$ and two of masses $(11,17,17)$ remain. Test every equally spaced triple $v,q,2q-v$ from the small, middle and translated large site lists respectively, whenever $2q-v$ belongs to that list. None remains.
* In $2,2,2$ use the three doubled-triangle tables at masses $10,18,16$, ordering the vertex loads of the middle nondecreasingly. Impose the same plane bounds on all three edge planes. Test the six vertical triples, each using one fixed site across the three levels. No table survives.

All counted rational planes have at least 21 labels. In every surviving proof case the terminal sets and any separately filled private fibers exclude all comparisons after rational specialization, contrary to $N>L(6)$. This proves the theorem. $\square$
