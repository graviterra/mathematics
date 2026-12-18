# A tetrahedral projection costs at most 115

[Setup](spatial.md#setting-and-inputs) · [Previous bound of 129](tetrahedron2.md) · [Cube exclusion](cube3.md)

**Theorem.** Suppose a dimension-six admissible array has $N>L(6)$ and full rational projection of dimension three inside the twenty sites of $3\Delta_3$. Then $N\le115$. This written proof uses the [middle-nine input](tetrahedron.md#two-tests-on-lines) and finite counts. There is no new Lean verification.

Use four nonnegative integral coordinates $p_i$ of sum three. Write $F_i$ for the labels on $p_i=0$ and their number, $a_i$ for the mass at $3e_i$ and $d_i$ for the mass at $\mathbf1-e_i$. Write $I_i$ for the sum of the three line masses in $F_i$ given by $p_j=1$ for $j\ne i$. Each noncorner boundary site counts once in $I_i$, its centroid three times, and its corners never. Put $O_i=N-F_i$. The [exterior count](tetrahedron.md#the-complement-of-a-facet) and lower-dimensional bounds give
$$
  F_i\le\lfloor(N-1)/2\rfloor,\quad O_i>N/2,\quad
  O_i\le84,\quad n(p)\le9.
$$
Assume $N\ge116$, so $O_i\ge59$. Every face spans its projected plane by the line cap $L(4)$ and the next inequality. Its lifted dimension is five, since $F_i\ge N-84>(N-1)/4\ge L(4)$.

## Inactive faces

A face is active if there is a comparison positive on all its labels and signed integral on the same labels, agreeing in projection. The mean can only be its centroid. Up to permutations of the three surviving coordinates $x,y,z$, the occupied positions of an inactive face are contained in one of these four sets.

1. $z\le1$.
2. $z\ge1$.
3. The positions left after deleting $3e_z,2e_x+e_z,2e_y+e_z,(1,1,1)$.
4. One entire edge and the opposite corner.

To check this, enumerate all subsets of the ten sites of size at least four. After dropping $z$, subtract the centroid and call the resulting list $A$. The centroid is interior exactly when no nonzero $a\in A$ has $\det(a,b)\ge0$ for all $b\in A$ or $\det(a,b)\le0$ for all $b\in A$. For a spanning list, put $g=\gcd_{a,b,c\in A}|\det(a-c,b-c)|$. The centroid is in the generated affine lattice exactly when $g$ divides every $\det(a,b)$, by comparing lattice indices before and after adjoining the origin. Keep the lists failing either test and remove proper subsets. There are three of each type above.

In type 1 the global layer $p_z=1$ is a doubled triangle, costing at most 51. Indeed if any midpoint has nine the endpoints have at most ten together and the remaining three positions cost 27. Otherwise the three midpoints cost at most eight each. Only one position of $p_z>1$ remains off the face, so $O_z\le60$. We return to this case below. In types 3 and 4 at least four of the ten positions with $p_z>0$ are missing, using $z$ at the opposite corner in type 4. This gives $O_z\le54$.

Type 2 means a whole edge is missing. Say it has endpoints $3e_k,3e_l$, and the complementary indices are $i,j$. Among the ten positions with $p_k>0$, three are missing. Three of the remaining seven lie on the line $p_l=0,p_k=1$. This line has at least $59-4\cdot9=23$ labels. It is straddled in $F_l$. The two positions with $p_l=0,p_k=2$ cannot both be missing, and the edge $p_k=p_l=0$ cannot be missing since two disjoint missing edges would leave only twelve sites. Thus $F_l$ is rational by the [straddled-line argument](spatial2.md#terminal-restrictions-and-binary-levels), and so is $F_k$.

In $F_i$ all sites have $p_j\ge1$. This is a translated doubled triangle. Its comparisons are on its three sides, of which two are already covered. The remaining line $L_i$ has $p_i=0,p_j=1$. Define $L_j$ similarly. Counting the two seven-site lists for $O_k,O_l$ gives
$$
 118\le O_k+O_l\le |L_i|+|L_j|+8\cdot9 .
$$
Here the six terms on the two lines are the four sites $2e_k+e_i,2e_l+e_i,2e_k+e_j,2e_l+e_j$ and the two centroids of $F_i,F_j$. Each line costs at most 26 by middle-nine. Thus each has at least 20 labels and is terminal. The two rational and two terminal restrictions cover all comparisons. At most two planes need simultaneous rational coordinates, so [simultaneous specialization](triangle.md#rational-specialization-and-supports) gives descent, a contradiction.

Return to type 1 on $F_i$. The layer $p_z=1$ has at least 50, so its vertices have at least eight and each of its sides has at least 25. The site $2e_z+e_i$ is occupied. Thus in each of the two faces other than $F_i,F_z$ the side at $p_z=1$ is straddled, since a whole edge missing was already treated. Both faces are rational. Comparisons in $F_i$ are confined to its line at $p_z=1$, which is rational, or to $F_z$.

Now $F_z\ge N-60\ge56$. If inactive it must itself have type 1 and splits into two rational lines. Its corresponding level one has at least 25 and at most 26 on the line in question, and level zero at least 30. If active, $F_z$ is terminal by the local argument below, which only requires activity of the face being tested. One terminal set with the rational sets suffices for specialization. This completes the inactive cases.

## A layer on the triangular grid costs at most 24

Take an admissible array over $3\Delta_2$ with **two** further heights. The [line count](tetrahedron.md#no-active-facet-can-have-deficiency-two-or-more) gives at most 25 labels. At 25 the eight possibilities, up to permutations of the three coordinates, are the following. Read the sites as the three corners, the six intervening boundary sites in cyclic order starting just after the first corner, and the centroid.
$$
 (0,0,1;4,4,4,4,4,4;0),\quad
 (1,1,2;3,3,3,3,3,3;3),\quad
 (2,2,2;1,4,1,4,1,4;4).
$$
For reproduction, loop over the ten entries from zero to four with sum 25 and test each side and each inner line by the [exact lists at mass nine](tetrahedron.md#model-8-within-a-facet). The orbit sizes are three, three and two.

The last two have an inner line of nine. The three parallel levels at coordinate values $0,1,2$ cost at most nineteen together by middle-nine. Adding the last corner gives at most 23 even at the site cap four.

In the first case all six noncorner boundary sites are full. The centroid is the mean both of two opposite such sites and of three cyclically chosen sites. For any sufficiently large good split prime $p$, take those three sites once each, then $(p-3)/2$ copies of the opposite pair. This gives a projected zero sum of length $p$. The [planar sum theorem and reduction](global.md#a-full-site-as-a-prescribed-mean) apply to the full height sets of these slots. The first $p-1$ choices and any two alternatives in the last slot realize every target, in particular zero. This contradicts admissibility even though the centroid is unoccupied.

## Nonterminal faces

All four faces are now active. Every inner line is straddled because the centroid is interior. A nonrational face has $I_i\le60$, and a nonterminal face has $I_i\le54$, by the two [straddling bounds](spatial2.md#terminal-restrictions-and-binary-levels). For a nonterminal face its full rational projection has dimension three by activity. We claim
$$
 F_i\le48,\qquad d_i\le8. \tag{1}
$$
If the projection admits a nonconstant binary row, the two layers each have the two-height bound just proved. Indeed a binary row in the original plane would contradict activity, so fixing it removes one of the three heights.

Without a binary row we have the stronger bound $F_i\le46$. Suppose otherwise. By the [local counts](spatial2.md#a-local-bound-in-affine-dimension-five) only local models 10, 11 and 12 need consideration. Outside their respective ground planes the masses are at most $22,20,21$. For model 10 use the [local pyramid count](quotient3.md#a-local-bound-by-gluing-the-four-faces), and for models 11 and 12 use five sites, or a line and three sites. The local ground therefore carries at least 25. The affine map to the original triangular grid cannot be injective on that plane, by the layer bound. Its image is a line, with all other positions on one side of that line. There must be at least three distinct occupied ground images. The only lines with three grid positions are outer edges and the three inner lines. An inner line is impossible by activity since the centroid is on it. So the ground maps into $p_j=0$ for some $j\ne i$. Then $O_j$ costs at most 22 in $F_i$ and at most $4\cdot9$ off $F_i$, impossible.

For the centroid assertion, take the unique extra rational row $s$ on $F_i$ modulo the base, normalized so the image of integral projected relations is $\mathbb Z$. Translate to make the signed readings at the centroid exactly $\mathbb Z$. Strictly positive representations of this centroid give an open interval avoiding integers by admissibility on the whole face. Its closure contains every attainable reading over the centroid, by mixing with a positive representation. Hence at most two values occur on the labels of the centroid itself. Each costs at most four in the residual plane, proving (1).

## The distribution forced by a twenty-label section

On an active nonrational face, any inner line of mass 20 has populations
$$
                         (6,8,6)
$$
in order, with eight at the centroid.

Indeed take the full rational projection of the **face** and restrict it to the line. As in the [straddling proof](spatial2.md#terminal-restrictions-and-binary-levels), this is a specified hollow projection in lifted dimension four. Its rank is exactly three since smaller ranks cost at most eighteen. All three levels of the line parameter are occupied by the site cap. This parameter is an integral affine reading on the specified projection in its generated lattice.

Use the [twenty-label covers](https://github.com/graviterra/mathematics/blob/5b9d3daf713b3bc1dc3f6b9527914e75ad9440f4/preprints/zakharov/2026-12-15/zakharov/solid/FILTER.md#why-the-filter-is-valid), using only their point, line and plane bounds. A strip or doubled-triangle quotient costs at most eighteen. The covers leave models 3, 8 and 10. In the latter two use the [population tables before any further projection](https://github.com/graviterra/mathematics/blob/5b9d3daf713b3bc1dc3f6b9527914e75ad9440f4/preprints/zakharov/2026-12-15/zakharov/TWENTY.md). Their hypotheses hold since only one height remains and each plane at nine has the integral moment congruence. In model 10 the vertical levels give $9,9,2$. In model 8 with all vertices empty any barycentric numerator gives $8,9,3$. In its other tables choose a numerator different from the occupied vertex and the distinguished neighbor. It gives $9,9,2$. Each contradicts middle-nine on the twenty labels, which are rationally realizable by terminal specialization retaining the specified projection.

In model 3 the [incidence count](https://github.com/graviterra/mathematics/blob/5b9d3daf713b3bc1dc3f6b9527914e75ad9440f4/preprints/zakharov/2026-12-15/zakharov/solid/FILTER.md#a-parity-obstruction-on-the-cube) gives one label at every vertex and two at each square center. Opposite vertex readings sum to two since the range is $[0,2]$. Each of the two color classes has constant parity by the occupied diagonal midpoints. The four red vertices span the cube, so their readings cannot all be one. They average one, hence consist of two zeros and two twos. The opposite blue vertices then do likewise. Exactly four square centers read one. This proves the asserted population.

## Two counts on all four faces

Every nonterminal face satisfies $F_i+I_i\le100$. For $F_i\le46$ use $I_i\le54$. Otherwise the face has a binary row, with each layer of size 23 or 24. At 24 each inner line costs at most eight since a nine would leave at most nineteen off the opposite corner by middle-nine, hence at most 23 including the corner. At 23 each inner line costs at most nine. Thus the layer mass plus its three inner line masses costs at most 50 per layer.

Suppose $F_3,F_4$ are nonterminal. If at least one of the remaining two faces, say $F_2$, is nonrational, counting at each position gives
$$
 4N=2F_1+\sum_{i=2}^4(F_i+I_i)+a_1+2d_1
 \le 3(N-1)/2+60+200+27.
$$
This gives $N\le114$. We handle two rational and two nonterminal faces below.

Suppose $F_4$ alone is nonterminal and all three neighbors are nonrational. Put $u=54-F_4-d_4$. Then $u\ge0$, and on each inner line of $F_4$ the two endpoint loads sum to at most $10+u$. For $F_4\le46$ this follows from $d_4\le8$ and the line cap eighteen. At 47 or 48 use the binary layers. Each layer of size 24 has centroid at most three and each inner line at most eight. A layer of size 23 has centroid at most four and inner lines at most nine, with at least one strictly below nine. For the finite checks use the same ten entries and tests as in the layer count, now rejecting also an inner nine whenever the layer mass minus the opposite corner exceeds nineteen. At 23 and 24 the numbers of tables are 668 and 60, with centroid maxima four and three and inner-line sum maxima 25 and 24 respectively. Thus each inner line costs at most $64-F_4$ for $F_4=47,48$, as required.

Let $\delta$ be the sum of the deficits from twenty of the nine inner lines in $F_1,F_2,F_3$. This time
$$
 4N=\sum_{i=1}^3(F_i+I_i)+2F_4+a_4+2d_4,\qquad
 \delta+2u\le3\lfloor(N-1)/2\rfloor+297-4N\le4.
$$
The final bound is four at 116, three at 117 and decreases thereafter. In particular $0\le u\le2$.

For each $j\in\{1,2,3\}$, consider the two lines $p_j=1$ on the two faces indexed by the remaining two elements of this triple. They share the endpoint $2e_4+e_j$. Their other endpoints are exactly the two ends of the corresponding inner line on $F_4$. Those loads sum to at most $10+u$.

* At $u=1$ each of the three pairs must lose at least one from forty, since two full lines give endpoint sum twelve. This contradicts $\delta\le2$.
* At $u=0$ suppose all three neighboring centroids have eight. Each pair must lose at least two. Indeed if one line has twenty and the other nineteen, their shared endpoint has six and their other endpoints have six and five. Their sum exceeds ten. If instead some $d_j\ne8$, all three lines on $F_j$ lose at least one. Thus both other neighboring centroids have eight. Their pair for this $j$ must lose at least two more, again impossible.
* At $u=2$ the displayed bound forces $N=116$, $a_4=9$ and all nine lines at twenty. All twelve noncorner edge positions then have six. Hence $116=F_4+9+3\cdot8+6\cdot6$, so $F_4=47$ and $d_4=5$. Each inner line of $F_4$ would have seventeen. This forces the binary layer of size 23 to have all three inner lines at nine, impossible.

This proves the count.

## Gluing face readings even at absent corners

With four terminal faces take their coefficient spaces $C_i$ as in [terminal specialization](triangle.md#rational-specialization-and-supports). Each is the full dual of the three heights or a plane. Unless there are four distinct planes containing a common line they admit simultaneous rational coordinates by the [four-plane argument](tetrahedron.md#why-the-terminal-restrictions-fit-together).

With one nonterminal face $F_4$ and at least one rational face, use the coefficient line $f$ of its reading $s$. Its boundary comparisons are covered by the three terminal neighbors. At its centroid take the at most two integer endpoints of the interval above. At each, unite all positive supports at that mean and reading, keeping the union only if it has at least two labels and a signed representation there. On the union $s$ is affine in the original projection, since varying a strictly positive representation along a projected relation cannot change an extreme reading. The union must gain a further rational row by activity. It is therefore terminal, and its coefficient space contains $f$. These lists suffice even if the centroid itself is absent.

At most two other proper planes occur, from the neighbors. With two distinct proper endpoint planes, their intersection gives $f$. Thus the only obstruction to simultaneous normalization is again four distinct planes through a common line, necessarily $f$. With just one distinct proper endpoint plane, the line in it and at most two further planes admit rational coordinates. For independent plane normals rescale the axes of the first plane after taking coordinate planes. For three distinct planes sharing a line, normalize in the quotient and lift to make $f$ rational as well. With fewer planes use an adapted basis. With no endpoint plane, one line and at most two planes also admit rational coordinates.

Now suppose $F_1,F_2$ are rational and $F_3,F_4$ nonterminal. Use the same endpoint construction on each nonterminal face, leaving their common edge to be covered. Let their two primary coefficient lines be $Kf,Kg$. If distinct, the edge is terminal since its coefficient space contains the two-dimensional span of $f,g$. That span is its only possible proper mark. Complete $f,g$ to a basis $f,g,h$. Apart from the common plane, the endpoint planes on the two faces have the forms
$$
 \langle f,h+a g\rangle,\qquad \langle g,h+b f\rangle
$$
with at most two values each of $a,b$. Translating $h$ by a multiple of each of $f,g$ and rescaling $f,g$ independently normalizes both lists into $\{0,1\}$. This gives simultaneous specialization. If the two lines coincide they are already a common line in all four coefficient spaces.

In the three exceptional arrangements a line $\Lambda$ lies in all four $C_i$, using the primary lines for the nonterminal faces. Join two faces if their common edge carries at least ten labels. This implies height rank three on projected relations of that edge by the cap nine in lifted dimension three. The graph is connected. A split two against two without links uses four edges of mass at most nine, covering twelve positions, leaving eight other positions. This gives at most 108. An isolated face costs at most $27+9=36$, forcing its exterior to have at least 80. By the [large-exterior argument](tetrahedron2.md#a-large-exterior-makes-the-other-three-faces-rational), all three other faces are rational. This falls outside the exceptional arrangements.

Let $G_i$ be the rational space of height covectors that, after an affine correction in the projection, read rationally on $F_i$. Its rational basis is a $K$-basis of $C_i$ by [evaluation on projected relations](tetrahedron.md#why-the-terminal-restrictions-fit-together). In the first case evaluate two neighboring planes on the relations of their link. They are rational subspaces there, so their intersection contains a common nonzero rational vector. Pull it back by injectivity to obtain $0\ne c\in\Lambda$ in both $G_i$. In the other two cases start with the covector of $s$. Now propagate $c$ unchanged across each link. Its evaluations on the common relations are rational and lie in the span of the rational basis from the next face. Independence forces the coefficients in that basis to be rational. Thus $c$ belongs to every $G_i$.

Modulo $\mathbb Q$, the height reading $c\,u$ on each face is affine in the projection. Record its predictions in $K/\mathbb Q$ at that face's three corners, even the absent ones. A corner is bad if its three predictions are not all equal. Draw the tetrahedral edges on which the two incident faces predict different affine functions. Each such edge has at most one occupied position, since the functions agree on all occupied positions. It has a bad endpoint, and each bad corner has at least two drawn edges.

On a drawn edge $vw$ direct an arrow from $v$ to $w$ if the position $2e_v+e_w$ is occupied. Each edge has at most one arrow. At a bad $v$, every outgoing arrow goes to another bad corner. Indeed the affine difference is zero at the indicated position and nonzero at $v$, so is nonzero at $w$. Here if the predictions of this particular face pair agreed at $v$, their difference would already have two zeros. Moreover at most one drawn edge at a bad corner $v$ can lack an outgoing arrow from $v$. Otherwise the face containing both such edges would have $p_v\le1$ everywhere since $3e_v$ is absent. This contradicts activity.

If there are $k$ bad corners, $m$ drawn edges between them and $n$ drawn edges to good corners, counting these arrows gives
$$
 2m+n-k\le m,\qquad 2m+n\ge2k .
$$
Hence $n=0$ and $m=k$. At every bad corner exactly two edges are drawn, with one arrow out and one in. This gives an argument **independent of the graph of large shared edges** once a common covector $c\in\bigcap G_i$ is known.

At each such corner $v$ exactly two of the three incident predictions agree. Let $D_v\in K/\mathbb Q$ be the third value minus that common value. On an arrow $v\to w$ the affine difference of the adjacent faces is $\pm D_v$ at $v$ and $\pm D_w$ at $w$, and vanishes at $2e_v+e_w$. Thus
$$
                          D_w=\pm 2D_v .
$$
Following any directed cycle of length $r$ gives $D_v=\pm 2^rD_v$, impossible for a nonzero element of the rational vector space $K/\mathbb Q$. No bad corner exists.

The four predictions thus interpolate one global affine function modulo $\mathbb Q$. Subtract a lift of it from $c\,u$. This gives a global rational row beyond the original projection, impossible. In every other arrangement simultaneous specialization already produces a rational admissible array of size $N>L(6)$. This proves the theorem. $\square$
