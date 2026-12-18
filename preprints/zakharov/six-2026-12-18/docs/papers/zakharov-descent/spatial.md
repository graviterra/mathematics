# Six dimensions with a three-dimensional rational projection

See the [current spatial bounds](README.md#remaining-cases-in-dimension-six) for the additional exclusions and the bound of 115 using middle-nine.

The [tetrahedral argument](tetrahedron.md) sharpens the bound below to 144, or 135 using the written middle-nine lemma. It builds on the other models and the planar quotient studied here.

**Written partial result.** Suppose a counterexample to Zakharov's stabilization conjecture in dimension six gives an admissible tuple whose rational projection has dimension three. In the twelve bounded spatial models, five models are impossible. In the remaining seven, **the population is at most 160**, and only the tetrahedron of side three can exceed 125. In the cube with its six face centers, the upper bound is **112**. The last two arguments use rationality on sufficiently large collinear sections.

This does not exclude all seven possibilities. It also leaves projections of other ranks to separate arguments. No new Lean replay is claimed.

## Setting and inputs

Use the characteristic-zero formulation of [Kryeziu, §§2–3](https://arxiv.org/pdf/2612.26343). Write $K=\overline{\mathbb Q}$. The matrix of affine evaluations has a first row of ones. On every nonempty set $I$ of labels, let $V_I$ denote the $K$-row space after restriction, and $B_I=V_I\cap\mathbb Q^I$. Admissibility excludes a strictly positive average on at least two labels agreeing with a signed integer affine combination of the same labels on all rows in $B_I$. Indeed such an agreement gives integral values on all integral rows, violating the torus test. A restriction is *rational* if its rational rows span its row space over $K$.

Put $X=L(4)$, $Y=L(5)$ and $Z=L(6)$. Assume $N>Z$ labels. By the dimension-five result and its lower-dimensional predecessors, their affine rank must be six. Take the rational projection in its generated lattice, assumed three-dimensional. Denote its columns by $p_i\in\mathbb Z^3$ and the three remaining entries by $u_i\in K^3$. Thus the global rational rows consist exactly of affine rational readings of $p$. The projected hull has no interior lattice point. Every site, line and plane carries at most $9,X,Y$ labels respectively, since lifting adds at most three dimensions and restrictions inherit admissibility. See [the dimension-five proof](https://github.com/graviterra/mathematics/tree/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/2026-12-15/zakharov) and [Kryeziu, Theorem 1.1 and Lemma 3.4](https://arxiv.org/pdf/2612.26343).

Use
$$
20\le X\le33,\qquad Y\ge\max(42,2X),\qquad Z\ge\max(96,2Y).
$$
The bounds through dimension five are recorded in the [endpoint package](https://github.com/graviterra/mathematics/tree/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/endpoint-2026-12-16). Doubling uses two adjacent layers. For 96, take all sign choices on six coordinates with two zeros, both in the first triple or both in the last triple. There are $6\cdot16$ points. In any forbidden comparison, coordinates with mean $\pm1$ are fixed. In the signed combination, select zero pairs having odd total coefficient. An odd number are selected. Every nonfixed coordinate has mean zero, so it belongs to an odd number of selected pairs. Fixed coordinates belong to none. In the disjoint union of two triangles, a subgraph with all its nonisolated vertices of odd degree is a matching. Its odd size must be one. Thus exactly two coordinates are nonfixed, and every label in the support must put both zeros there, a contradiction.

## Coordinates and covers

We use the one-based order of the twelve arrays of [site coordinates](https://github.com/graviterra/mathematics/blob/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/2026-12-15/zakharov/solid/ten.json). Use only the field `points` in each array, with site indices starting at zero. Its other field concerns a different problem. The bounded-model alternative and the exceptions admitting projection to a strip or a doubled triangle are explained in [the spatial proof](https://github.com/graviterra/mathematics/blob/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/2026-12-15/zakharov/CLOSURE.md) and [Kryeziu, Appendix A](https://arxiv.org/pdf/2612.26343). Kryeziu uses different representatives and numbering. A strip with two lattice levels costs $2Y$. The doubled triangle is a separate planar case.

Write $(x,y,z)$ for the coordinates in the arrays. The following covers are checked by substituting the listed sites.

| Model | Sites | Upper bound on $N$ | Cover |
|---|---:|---:|---|
| 1 | 14 | $3X+18$ | $(t,t-1,t),(0,0,t),(t,1,3-t)$ for $0\le t\le3$, plus $(1,0,0),(1,1,3)$ |
| 4 and 11 | 18 | $Y+45$ | The thirteen sites at $z=0$ and five others |
| 5 | 10 | $90$ | Ten sites |
| 7 | 12 | $4X$ | $(t,t,t),(1,t,0),(1+t,0,1+2t),(2,1+2t,2-t)$ for $0\le t\le2$ |

Every cost is at most $Z$, so these five models are excluded.

**Model 2.** Eight sites satisfy $x-2y+z=2$, hence $N\le Y+54$. Necessarily $43\le Y\le53$ and $N\le107$. In fact $X\ge21$. Count the plane twice, the following six lines once each, and the sites numbered $2,5,5,6,7,7,9,11$ once per occurrence.
$$
(0,2,4),\quad(1,2,3),\quad(1,5,8),\quad
(1,9,13),\quad(4,7,10),\quad(4,9,12).
$$
These triples are lists of site indices. Each site is counted three times. Thus $3N\le2Y+6X+72$, impossible for $X\le20$ since $2Y\le N-1$ and $N\ge97$.

**Models 6, 9 and 12.** The following plane and line leave just three sites uncovered.

| Model | Plane | Line | Remaining indices |
|---|---|---|---|
| 6 | $z=0$ | $(1,0,t)$ | $6,9,11$ |
| 9 | $y=0$ | $(1,t,0)$ | $4,11,12$ |
| 12 | $z=0$ | $(t,0,1)$ | $2,4,10$ |

Consequently $N\le Y+X+27\le3Z/4+27\le Z+3$. Combining with $N\ge\max(97,2Y+1)$ gives $47\le Y\le52$, $22\le X\le26$ and $N\le105$. The part of the line outside the plane carries at least $N-Y-27\ge22$ labels. The three remaining sites together carry at least $N-Y-X\ge25$ labels, so each has at least seven. In model 6 the three lines on the index sets $(0,5,10,13),(1,2,3,4),(7,8,10,12)$ together with sites $6,9,11$ cover the model. Thus $N\le3X+27$ and $X\ge24$ in this case.

**Model 10.** The planes $z=0,1$ and the apex give $N\le 2Y+9$. Only six sites are in the middle plane, so $N\le Y+63$, forcing $Y\le62$ and $N\le125$. The middle sites also form a doubled triangle. Counting its three sides and three midpoints gives $2N\le2Y+3X+45$, including the base and apex twice.

## Rationality from lines

Call a line in the projection *heavy* when it carries at least 21 labels. Call a site *large* when it carries at least five. Two facts make it possible to combine information from several heavy lines.

1. A heavy line gives a rational restriction by [Kryeziu, Proposition 4.3](https://arxiv.org/pdf/2612.26343#page=16), since its lifted affine rank is at most four. Differences of $u$ within a large site span $K^3$, by the two-dimensional cap of four.
2. For a connected collection of heavy lines, with adjacency through shared large sites, one change of height basis makes all within-site differences rational on the collection. It also makes $\sum_i a_i u_i$ rational on each line whenever the rational coefficients $a_i$ satisfy $\sum_i a_i=0$, $\sum_i a_i p_i=0$ there. To see this, use three independent differences from a large site on the first line as the height basis. Rationality of the restriction implies that every rational combination of columns vanishing in the base has rational coordinates in this basis of the vertical space. Indeed the kernel of the restricted matrix is defined over $\mathbb Q$, and the three differences form a basis of the kernel of projection on the column span. Transfer to the next line using three differences at the shared large site. This change of basis is rational. We use this only for collections where each line contains a large site.

We may also subtract a $K$-affine function of $p$ from the heights. Say a site is *known* in a given choice of coordinates if all its labels have rational heights.

**Completion on one line.** Suppose every occupied site outside a particular line is known and the line contains two distinct known occupied sites, one large. Suppose also that the line contains at least three occupied sites. This is impossible under the global projection hypothesis. Indeed the line has a projected middle site expressible as a strictly positive rational average of all its labels and also by the single site. For the positive representation, give small positive weights to all intermediate labels and distribute the balance between the extremes. Admissibility forces some rational row on this restriction beyond the projected affine readings. Write it as $f(p)+c\cdot u$, with $c\ne0$. Taking differences at the known large site shows $c\in\mathbb Q^3$. The two known sites then give rational values of $f$ on the entire rational line. Consequently $c\cdot u$ is rational everywhere, contradicting the choice of the global rational projection.

## Model 3 admits at most 112 labels

The fourteen sites are the vertices of a parallelepiped and its six face centers. Color the vertices red and blue by parity in cube coordinates. The four red indices are $0,4,10,12$, with opposite blue indices $13,9,3,1$ respectively. Each face has a red diagonal and a blue diagonal. Index both colors by $1,2,3,4$ in these orders. The red diagonal $ij$ meets the complementary blue diagonal $kl$ at their common center.

Assume $N\ge113$. Assign each site deficit nine minus its population, so the total deficit is at most thirteen. Call a diagonal light if its three sites have total population at most twenty. Each light diagonal costs at least seven deficits. Thus any two light diagonals meet at a site. The only possibilities are a family of edges in one color forming a subset of a star or a triangle, or the two diagonals of one face. There are at most two sites that are not large. When two such sites exist, every light diagonal meets at least one of them, since disjointness would cost at least $5+5+7$.

The heavy diagonals are connected through large sites. Here are the details.

* A whole color with no light edges is connected, because two small vertices would already make their edge light. A color with one edge missing is also connected. If two vertices are small they are the endpoints of the missing edge. Otherwise deleting the at most one small vertex leaves a connected graph, and each remaining edge meets a large vertex. When each color has one edge missing, at least one of the five common centers is large.
* Suppose only red edges are missing. The blue edges are connected. Every heavy red edge with large center meets them. A heavy red edge with a small center has a large endpoint. If both endpoints are large, some other red edge touches it, since deleting at most three edges from the complete graph on four vertices cannot isolate a single edge. If its other endpoint is small, every light edge must pass through that endpoint, since the small center belongs to no light edge. So again the large endpoint has another heavy edge. If a second small center occurs, every light edge would have to meet one of the two small centers. In that event choose an adjacent heavy edge with large center, since in the complete graph there are four adjacent edges and at most one other small center.

Normalize the heights on this connected collection as above. At every covered site pick a representative height modulo $\mathbb Q^3$. Regard these values in the $\mathbb Q$-vector space $K^3/\mathbb Q^3$. The value at the middle of a heavy diagonal is the mean of the endpoints. Hence, writing $r_i,b_i$ for the red and blue values and $S=\sum b_i$, each doubly heavy face gives
$$
s_i+s_j=0,\qquad s_i=r_i+b_i-S/2.
$$
Here, if a vertex is uncovered, assign it a temporary arbitrary value. A graph containing a triangle and connected on four indices forces $s_i=0$ throughout. This means the values agree with an affine function of the three projected coordinates. Indeed four red vertices form an affine basis, and the opposite vertex is twice the cube center minus the given vertex. The mean of the four red values equals the mean of the four blue values when all $s_i$ vanish. Subtract a lift of this affine function to $K^3$.

With zero, one, or two adjacent light edges of one color the doubly heavy graph is connected and contains a triangle. All sites become known. For two light edges of different colors on one face the same argument makes every site except that center known. For three light edges through a red vertex, the doubly heavy graph is a triangle on the other three indices. The three corresponding $s_i$ vanish and the uncovered red vertex can be assigned a value making the fourth vanish. All sites except possibly that red vertex become known. The case of a blue star follows by interchanging colors. An exceptional site, if occupied, is ruled out by completion on any incident light diagonal with the other two sites occupied and at least one large. Such a diagonal exists because those pairs are disjoint and each unsuitable pair costs at least nine deficits. If there is no occupied exception the whole configuration is rational, also impossible.

There remains a triangle of light red edges. The doubly heavy graph is a star, so the four $s_i$ are one common vector up to signs. If this vector is zero the preceding affine argument applies. Otherwise choose a representative $v\in K^3$ of it. Subtract the affine function fitting the four blue values. Now all heights are rational vectors plus rational multiples of $v$, since all centers lie on heavy blue diagonals. On a light red diagonal, the sum of the endpoint values minus twice the middle value is $\pm 2v$ modulo $\mathbb Q^3$. Every site is occupied, since an empty site would leave at most four deficits for a light diagonal avoiding it. At least one site on each light line is large. A rational row $f(p)+c\cdot u$ beyond the projected readings must exist there, by the middle-site argument. Differences within the large site are rational and span $K^3$, forcing $0\ne c\in\mathbb Q^3$. The diagonal relation forces $c\cdot v\in\mathbb Q$, giving an extra global rational reading. This final contradiction proves $N\le112$.

## Model 8 admits at most 160 labels

Use four nonnegative integer coordinates summing to three, the fourth given by $3-x-y-z$. The sites comprise four corners $3e_i$, twelve edge sites $e_i+2e_j$ for $i\ne j$, and four face centers $\mathbf1-e_i$. Denote their total populations by $A,B,D$. The four facets give $3A+2B+D\le4Y$. The six outer edges give $3A+B\le6X$. The twelve sides of the four sections where one coordinate is one give $2B+3D\le12X$. In particular
$$
N\le\min(6X,2Y+18),\qquad 6N\le8Y+12X+36.
$$

Assume $N\ge161$. Again assign deficits from nine, now totaling at most nineteen. Let $a,b,d$ be the deficit totals at corners, edge sites and centers. Then $3a+b\ge216-6X\ge18$. A light outer edge costs at least sixteen deficits among its four sites, so at most one outer edge is light, since two share at most a corner. Call the twelve three-site lines in the sections *inner lines*. In each triangular face the three inner lines pair its six edge sites through the center. Each edge site belongs to two such lines, one in each incident face.

The heavy outer edges belong to one connected collection of heavy lines through large sites, allowing inner lines as links. If at most one corner is small, the graph on the large corners is connected and every heavy edge meets it. With at least two small corners, $b+d\le9$. With two, all heavy edges incident to a large corner are connected through the two large corners, unless the edge joining the latter is light. That exception is impossible, since a light edge disjoint from the small corners costs sixteen further deficits. With three small corners all edges incident to the large corner are directly linked. Four small corners are impossible.

To connect a heavy edge with two small endpoints when there are exactly two small corners, consider the four inner lines through its two edge sites. Each leads to one of the four neighboring outer edges and at least three lead to heavy ones. Among any three of these inner lines there are two disjoint triples, using distinct edge sites and distinct centers. At least one of the two has total deficit at most four, hence is heavy with all sites large. This connects the given edge. With three small corners $b+d\le4$ and every inner line works. Each edge with two small endpoints has at least one heavy neighboring edge through the large corner.

Normalize heights on this collection. Work modulo $\mathbb Q^3$ as in model 3. A heavy outer edge has at least three occupied sites. Their values are affine along it, so even an empty corner gets a predicted value from each incident heavy edge. These predictions agree, as follows.

Let $i$ be an empty corner. For incident heavy edges $ij,ik$, the corners $j,k$ are occupied. Their joining edge $jk$ must be heavy since it avoids the nine deficits already spent at $i$. Denote the predictions for $i$ by $v_{ij},v_{ik}$ and the actual values at $j,k$ by $w_j,w_k$. Each heavy inner line on this face connects to the normalized collection via at least one large edge site. The three inner lines, when heavy, predict the following values for three times the face center.
$$
w_j+w_k+v_{ij},\quad
w_j+w_k+v_{ik},\quad
w_j+w_k+(v_{ij}+v_{ik})/2.
$$
Any two predictions force $v_{ij}=v_{ik}$. At most one face has two or more light inner lines. Otherwise four such lines, two in each of two faces, cost at least 28 deficits with each noncorner site counted at most twice, whereas $b+d\le10$. If all three edges through $i$ are heavy, at least two pairwise comparisons therefore work, which suffices. If one edge through $i$ is light, the face through the other two has all inner lines heavy, since its inner lines are disjoint from the light edge and $16+7>19$. This proves consistency, including when two corners are empty.

Subtract a lift of the affine function fitting all four actual or predicted corner values. Every occupied site on a heavy outer edge becomes known. A heavy inner line with both endpoint sites on heavy edges gives a known center, since its endpoints are occupied, one of them large, and the midpoint relation holds modulo $\mathbb Q^3$.

* If all outer edges are heavy, at most one center can fail this test. Two failures require six light inner lines, whence $3d+2b\ge42$. Adding $3a+b\ge18$ gives $a+b+d\ge20$. For a single unknown occupied center there is an inner line with two occupied endpoints, one large. Otherwise each of three disjoint pairs of endpoints costs at least nine deficits. Completion on that line is impossible.
* If one outer edge is light, every center has an inner line disjoint from that edge. The disjoint line must be heavy, so every center is known. Only the two interior sites of the light edge can still have unknown heights. If both corners of this edge are occupied and at least one is large, completion applies immediately when any unknown site is occupied.
* In the remaining case the corners of the light edge cost at least nine deficits, so $b+d\le10$. An occupied interior site on that edge is known as soon as one of the two inner lines through it is heavy. Indeed the center and the opposite endpoint of that line are known, at least one large, so they determine the remaining value modulo $\mathbb Q^3$. Two unknown occupied sites would require two disjoint light inner lines, one through each site in different faces, costing at least fourteen deficits. If just one site remains unknown, the other interior site must be large, since the light inner line through the unknown site costs at least seven deficits disjoint from the other interior site. At least one corner is occupied, since two empty corners leave at most one deficit. Completion on the outer edge now applies.

In every case we either get a contradiction on one line or obtain an entirely rational tuple, contrary to the rank-three rational projection. Thus $N\le160$. In particular $Y\le79$ would be necessary in this model. This argument uses the rationality of large restrictions in dimension four and the stated lower-dimensional bounds. It does not require the proposed value of either $L(4)$ or $L(5)$.

## Appendix. A doubled triangle inside a rank-three projection

**Claim.** If a tuple as above has a specified projection by two rational rows into the six lattice sites of $2\Delta_2$, then $N\le135$. Together with the bounded cases and the strip exclusion, this proves **$N\le160$ for every counterexample of full rational projection rank three**.

We use the [triangle argument](triangle.md), distinguishing the specified two rows from the full rational projection of rank three. Complete the specified rows by four height rows $U$. Use the same notation $a_i,x_i,s_i$ for the corner, opposite midpoint and opposite side masses, and $h_i,k_i,e_i$ for the rational rank, affine rank and deficiency on side $i$. The triangle counts, the middle-section bounds (1), and the exclusion of three terminal sides require only that the two specified rows are rational, independent modulo constants and take values in this triangle. In particular all six sites occur,
$$
a_i<x_i\le X,\quad s_i\le Y,\quad
\sum_i x_i=2N-\sum_i s_i\ge (N+3)/2.
$$
Some side $C$ has $e_C\ge2$, so $2\le h_C\le3$ and $x_C\le18$.

Suppose $N\ge136$. The midpoint total is at least 70. The other two midpoints have combined mass at least 52, so each has at least 19 and one exceeds 20. By (1), label their sides so that $h_A=5$ and $h_B\ge4$. Call a corner full if it has at least ten labels, in which case its height differences span $K^4$. If any corner $i$ is not full, then
$$
x_j+x_k=N-s_i-a_i\ge (N+1)/2-9>59,
$$
and both other midpoints exceed 20. Hence the only possible such corner is $C$, and in that case $h_A=h_B=5$. Both extreme corners of side $C$ are full in all cases. Thus every side has $k_i=5$.

**If $h_C=2$.** Use the normalized coordinates $(t,z)$ on this side. At $t=1$ the closed section has length at most one, since its interior contains no integer. The extreme intervals each have integral length at least one by the full corner condition. Their half-sum is in the section, so both have length one and the section equals their half-sum. It contains a middle label with integral $z$ and has no integer in its interior, so its endpoints are integral. A shear and translation give two layers $z=0,1$. Each extreme corner then has mass at most 18, since each of its two sites lifts to affine dimension at most three. If $h_B=4$, we get
$$
N\le 18+18+17+33+20+18=124.
$$
If $h_B=5$, then $s_C=N-a_C-x_A-x_B\ge136-17-66=53$. Each layer has affine dimension at most four and mass at most 33, hence mass at least 20. Both layers are terminal by Proposition 4.3. The coefficient space $C_C$ defined in the triangle argument is a line. The two layer spaces are full or hyperplanes containing that line, simultaneously rationalizable by taking a basis adapted to their intersection. The two other sides are rational. Select all three sides and both layers for simultaneous specialization. Any comparison on $C$ has to use just one layer by the two-valued reading $z$, so the terminal sets exclude every comparison. This contradicts $N>Z$.

**If $h_C=3$.** Normalize by the three corner references as in the triangle argument. Let $G_i$ be the rational vector space of coefficient vectors $c\in K^4$ for which $c^t U$ is rational on side $i$. Each has dimension $h_i-1$ over $\mathbb Q$. The relevant difference from an exact rank-two projection is
$$
\dim_{\mathbb Q}(G_A\cap G_B\cap G_C)=1.
$$
Indeed the triple intersection gives precisely the global rational height readings. Any rational affine reading on all labels has rational base adjustment by evaluation at the three references, and the constant and two base rows account for three of the four rational rows. At any full common corner the evaluation argument from the triangle proof still embeds the sum of the two incident $G_i$ in $\mathbb Q^4$ and preserves linear independence over $K$. Hence if $h_B=5$, both $G_A$ and $G_B$ contain $G_C$ using its two full extreme corners. This contradicts the displayed dimension since $\dim G_C=2$.

It remains that $h_B=4$. All corners are full. Now $G_A$ contains $G_B$ and $G_C$. These last two have dimensions three and two with a one-dimensional intersection, so their sum is $G_A$. Choose a rational vector space complement of $G_B\cap G_C$ in $G_B$ and let $E$ be its $K$-span. Then
$$
K^4=C_C\oplus E,\qquad C_B=K(G_B\cap G_C)\oplus E.
$$
All four height rows in this frame are rational at every corner, because the two incident spaces there span $G_A$. The two rows from $G_C$ are rational on all of $C$.

Apply the rank-three middle-section argument of [the triangle proof](triangle.md#rational-specialization-and-supports) on $C$. With at most three maximal supports, each mixed support is terminal and contributes at most one line in $E$ after quotienting by $C_C$. A basis change in $E$ rationalizes those lines and preserves $C_B$ and $C_C$. Simultaneous specialization of the sides and these supports works since $A,B$ are terminal and cover both extremes of $C$. With four maximal supports their middle labels are disjoint. Use the [fixed-data lemma](triangle.md#fixing-rational-data-on-part-of-a-support) on each mixed support with the two residual rows from $E$, keeping the rational extreme values. Singleton supports need no constraint. Specialize $A$ and $B$ separately as terminal sets with all corner entries fixed. These choices agree on overlaps, and again give a rational admissible tuple of size $N>Z$. This finishes the claim.
