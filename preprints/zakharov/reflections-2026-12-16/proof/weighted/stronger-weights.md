# Twice the midpoint weight and a reduction at 122

Written mathematics. Use the terms and proof of [the weighted count](weighted-palette.md). The [116 argument](exceptions.md) strengthens Section 4 under its sharp caps and explicitly separates the arithmetic verified in Lean from its geometric inputs. Only the flat caps 2 and 4 are needed for Section 1. None of the restrictions special to 123 are imposed there.

## 1. Every rank-three face pays one third per midpoint

Improve the high-rank midpoint weight in the two-stage argument from 1/6 to **1/3**. This works under any refinement separating distinct lattice points whose intersection pattern has rank below three. It does not require controlling the cost of that refinement.

Write b for the number of charged midpoint tokens on a rank-three face, a for the charged old tokens, and B for the number of exact-R identifiers outside the old identifiers. The earlier proof gives B≥a+1 whenever charged. Only b≥4 needs an improvement to B≥a+2. In this case the four old vertices on the face have the same binary color, since every other partition of four vertices gives at most three same-color pairs. Thus the polygon is twice a lattice quadrilateral up to translation in its saturated planar lattice. We use the same two-stage assignment, with the following harmless ordering convention. If a proxy of an old loss lands in A_R, choose an exact-R site in its identifier as its collision witness, as before. A midpoint token charged directly at its own exact-R site will not require a separate witness.

Two distinct points of one identifier with common pattern R give all three raw line residues from the segment between them. The two points one primitive step from the ends are exact-R. If the ends are both exact-R, there are at least three exact-R identifiers. We make the following elementary observations.

### A long old diagonal

If a diagonal has primitive length at least six, its interior gives all three line residues. The vertices on either side have absolute heights at least two and even. At each signed unit height the triangular cross-section has length at least three, giving at least two consecutive strict interior lattice points. The two heights and the base are disjoint modulo three. This gives at least seven identifiers among the old vertices and exact-R sites, more than enough.

### An old vertex shares an identifier with an exact-R site

Use the primitive line joining them, with old vertex at (0,0), site at (l,0), l≥3. The line contributes three identifiers. All old coordinates are even. We seek three more identifiers off the line.

If the line supports an edge, its length is at least four. A vertex at absolute height h≥4 supplies strict sections at heights one and two of lengths at least three and two, yielding two and one residues respectively. If the maximum height is two, the two remaining old vertices both have height two. The middle section between parallel edges of lengths at least four and two has length at least three. Take two strict points there and an upper vertex.

Otherwise there are old vertices on both sides. If any absolute height is at least four the unit section there has length at least 9/4, and on the other side length at least 3/2. These yield two and one strict residues. We may assume that all old heights are 0, 2, −2. If two vertices occupy one of the outer rows, they either give two distinct residues there (and an opposite nonzero residue at the intervening unit height on that same side) or span a segment of length at least six. In the latter case the section halfway to the origin has length at least three, and the two strict residues there together with one old residue suffice.

Thus the fourth vertex is on the base, giving a diagonal of even length at least four. By the long-diagonal case assume length four. Set the other vertices to (2u,2) and (2v,−2). Their diagonal meets the open base at (u+v,0). The strict unit-height points have coordinates (u+1,1) and (v+1,−1). If the two off-line old vertices add no further off-line residues then

    2u ≡ v+1,   2v ≡ u+1   (mod 3).

Consequently u+v ≡ 2 (mod 3), and 0<u+v<4 forces u+v=2. An integral shear gives vertices (0,0), (4,0), (0,2), (4,−2). The four side midpoints (0,1), (2,1), (2,−1), (4,−1) have four distinct raw residues that are disjoint from all other lattice point residues in this polygon. A charged side midpoint must therefore itself be exact-R. Indeed a direct collision or matching an exact-R identifier would require another point in the polygon, and no side has an edge proxy since each side has primitive length two. There are at least two charged sides when b≥4. These supply the additional identifiers, beyond the five already counted on the diagonal and the two unit rows.

In all cases at least six identifiers occur among the old vertices and exact-R sites. Since a≤4−m0 this suffices.

### No old identifier in A_R

For a≥2 either at least three vertices have one identifier, providing a long diagonal, or the two equal-identifier pairs are on opposite edges (the case of two diagonals is already covered). Each congruent edge has length at least six. Use one as horizontal base. If some height h≥4 occurs, the open sections at heights one, two, three have lengths at least 9/2, 3, 3/2, giving at least 3+2+1 exact-R residues. Otherwise both remaining vertices have height two. Every collision in the polygon is now confined to a row. If a congruent row has exact-R open edge, its length at least six provides three distinct raw residues among its interior points. Their refined identifiers are outside all old identifiers by this case’s hypothesis. The open section at height one, between parallel rows of lengths at least six, provides three further interior residues. Thus B≥6. If both open edges have strictly larger patterns, every old loss on either row is internal to the larger pattern and no proxy there can transfer it to R. This contradicts a≥2. This distinction matters because sharing a raw residue need not imply sharing a refined identifier.

For a=0 it suffices to have two different exact-R sites, since equality of identifiers then supplies the third. An actual collision of two distinct points supplies two sites. With no such collision, all charged midpoints are exact-R, and any one point accounts for at most two of the four or more charged pairs.

For a=1 the only possible failure is exactly two exact-R identifiers. These give just two actual exact-R sites by the preceding line-residue observation. There is then only one possible unordered collision pair of distinct points of common pattern R, since its ordinary trisections must be these two sites. That pair already witnesses the old charge. It cannot witness a midpoint charge as well, as detailed below. Consequently all charged midpoints are exact-R and at their own original locations. Only one point in a convex quadrilateral can be the midpoint of two different old pairs, namely the diagonal intersection. Two actual sites thus account for at most three charged pairs, a contradiction.

For the nonduplication just used, an old direct witness consists of two old vertices. A proxy charged to R has a nonvertex losing proxy. If charged via A_R it would itself be distinct from the two trisections and its exact-R matching witness would be a third exact-R site, impossible. So an old proxy witness here has a losing proxy and its retained winner, outside all A_R. A proxy is never an original midpoint. Its rank-four edge has primitive length divisible by three, and the proxy is one primitive step from an end, whereas a midpoint on that edge would be halfway along it. Thus this witness cannot be the first-stage collision of an original midpoint, nor a second-stage collision of another losing proxy, since the old losing proxy is not a winner. A second-stage charge through A_R at a point not itself exact-R is impossible for the same third-site reason.

This proves B≥a+2 whenever b≥4. The larger midpoint weight follows.

## 2. What changes at 122

At n=122 the quotient of quartic rows has dimension four, rather than three. The following deductions use quartic independence of X, the written one- and two-carrier localization, and the four-site interpolation lemma in nextphase/note/incidence-next.md. The two-carrier localization still applies, since the dimension lower bound even with the 33 cap is 122−2(33−5)=66>42.

For one carrier A, any set of at most four private classes is independent unless four sites lie on a chord through two old vertices. This applies also to all sites with patterns A or AB together for a fixed B. Localize to A,B and contract by the exposing form of A. All extras vanish. The remaining cubic relation on B misses the common labels of A,B whenever there is an AB point. Cubic full support forces every outside-A coefficient to vanish. Now apply four-site interpolation on A.

Call A saturated if its private classes span the four-dimensional quotient. If not saturated, either there are at most three sites, or all private sites lie on one old chord, by applying four-site interpolation to every four. There is at most one saturated A. Indeed, suppose A and B both saturated and take a third carrier C, which exists since 122−2·33>32 and a repeated color outside the union has a nonvertex midpoint. Its interior marker class has an expression on A and one on B. Localize the two expressions to C,A and C,B, respectively. The two old coefficient lists agree outside A∪B by subtracting the expressions and localizing to A,B. Form one lift of the C marker by its own row plus old C terms, using the first list outside A and the second outside B, with arbitrary coefficients on C∩A∩B. Its contractions by all three exposing forms vanish. This contradicts the single-marker contraction argument in incidence-next.md. More explicitly, a foreign contraction gives a cubic expression of the C marker on C vertices spanning dimension four by low-dimensional separation. The C cubic rows are independent by the boundary supplement. Thus the map from annihilating forms into cubic relations on C and its marker has image of dimension at most one, and kernel of dimension at most one because the expression spans four affine dimensions.

There is an additional restriction on **exact pair sites alone** at 122. Either there are at most four, or all but at most one lie on a single line. Here the line need not pass through two old vertices. Indeed take any five on A,B. Localize their quartic dependence to the intersection by contracting successively by the two exposing forms as in the preceding argument. In that intersection there are at most nine old vertices under the written three-flat cap. If a minimal dependence uses all five new sites, write m for its number of old vertices. When the support spans three-space, full support makes the quadratic evaluation column space isotropic for the diagonal form of relation coefficients. Hence its dimension is at most (m+5)/2. On the old vertices the quadratic rank is at least m−1 by the dimension-three interpolation bound (and at least m below dimension three), so m≤7. Thus there are at most twelve points in this circuit. A plane has at most four old and five new points, totaling at most nine. Unless a line has six points, one can separate any chosen point from all others by a quartic. Indeed project the other homogeneous vectors modulo that point. In dimensions 1,2,3 there are at most 4,8,11 vectors respectively, so the Rado–Horn independent-set partition into four groups gives four linear separators. The same partition applies if the support spans dimension at most two directly, since the plane holds at most nine points. If a line has at least six points, the circuit is precisely six collinear points by quartic interpolation on a line. At least four are new. A dependence using fewer than five new sites gives the old chord case by four-site interpolation. Therefore every choice of five new points includes four collinear. Fix such four on a line. Two further off-line points together with three of those fixed points violate this condition. This establishes the restriction.

These statements do not give the private and pair counts used at 123. In particular, a nonsaturated carrier can have three noncollinear private sites, multiple such carriers are possible at this level of argument, and a saturated carrier has no private-site bound from four-site interpolation alone. The 123 floor on M cannot be carried over without a separate argument.

## 3. A conditional exclusion at 122

**Theorem.** Assume the previous localized four-site result, caps 2,4,11,32 and at most twelve old pairs with any given center in a carrier. A 122-vertex configuration must have an exact pattern of size one or two whose lattice nonvertex classes span the four-dimensional quartic quotient. More generally the same conclusion holds with the face cap 33 if one uses eleven instead of twelve opposite pairs. Thus a hypothetical configuration must have either the single possible saturated private family, or some full-rank exact pair family. The earlier 123 proof does not establish that these are impossible.

Suppose to the contrary that no such pattern is saturated. Each exact singleton or pair family consists of at most three sites, or lies on an old chord. This follows from four-site interpolation as above. In fact the following argument requires only this size-or-chord condition. Let M count the carriers. Use four types for their private families.

* U has one site.
* D has two.
* L has three or more collinear sites.
* T has three noncollinear sites.

Let t on a carrier count old vertices of its private binary colors. Reserve c colors there, with c=1,2,2,3 respectively. Different carriers cannot share private colors. Every matching vertex is 2q−r for different private sites q,r, by taking its midpoint with r. This gives t≤0,2,2,4, respectively, using the flat caps. The three noncollinear sites have distinct binary colors, since two of the same color would require a private midpoint. A collinear family has consecutive private lattice points.

A binary class of s old vertices has degree sum at least 2s−2, except possibly for a class of three all of degree one. Indeed at s≥5 a degree-one vertex is impossible by the private midpoint bound of three partners (two in the collinear case). At s=4 two degree-one vertices are impossible by the cross-midpoint argument in weighted-palette.md. A class of three degree-one vertices gives a triangle of three distinct private midpoints on one T carrier. These midpoints determine the original vertices, so there is at most one exception per T carrier. Sum over the remaining 32−sum c colors and add at least one incidence for each old vertex in a private color. Writing T also for the number of type-T carriers gives

    33M ≥ 2·122 − sum t − 2(32−sum c) − T ≥ 180+M.

Thus M≥6. This incidence argument does not use any restriction on exact pair sites.

### Two palettes

Call a site active if it is an old midpoint. Call a lattice point admissible if it is a convex combination of old vertices with a power of three as denominator. An active point cannot be admissible. Given a positive old combination of odd denominator m and a midpoint representation on x,y, multiply the former by m and subtract (m−1)(x+y)/2 to give an integral affine representation. Combining the positive representations gives a strict positive representation on the same union, contrary to the unit subset test.

Build two counts of K and K_out(F). Both count all private and exact pair sites as extra identifiers before splits, except for collinear families with more than three sites where only three consecutive sites are retained. Both count one identifier per old vertex.

1. The first count uses all lattice points, including the Section 1 weight H/3.
2. The second uses only admissible points for old payments, plus the same reserved extras. Here H is not counted. The old payments in weighted-palette.md remain valid with this restriction, using only the weak local count proved below.

The cost of refining low-rank conflicts of exact private pattern is at most 0,1,2,3 on U,D,L,T respectively for both palettes. This leaves a private contribution g=1,1,1,0 respectively. For clarity, on a line of exact-pair sites all lattice points strictly between the extremes of the polytope section have the same exact-pair pattern, by exposure as for private sites. In either palette at most two further points lie on that line beyond the three reserved points. Even if one prescription removed sites used as ordinary trisections, the fact that the two trisections exist in the original polytope still bounds the possible low-rank conflicts. Process the collinear splits first, always isolating an offending endpoint at cost at most one per isolation. Since three retained line sites have three different residues, at most two isolations per such line are required.

For exact-pair families, let w be the net contribution in the first palette and v in the second, and d the number of active sites. Four cases give the following lower bounds.

| Sites | w | v |
|---|---:|---:|
| One | 1 | 1 |
| Two | 1 | 2−binom(2−d,2) |
| Three noncollinear | 0 | 3−binom(3−d,2) |
| At least three collinear | 1 | 1 |

Indeed any conflict of exact pair pattern in the first three rows has neither endpoint among the reserved private or pair markers. An endpoint of such low rank would have to be an exact site of that pair, which together with its two open trisections would give three collinear sites. So in the second palette both endpoints must be admissible. Their two ordinary trisections are admissible too, hence inactive, and determine the endpoints uniquely. This proves the v column. A rank-one conflict involving a pair marker is already paid by its private family. It does not need a second split.

Here is the weak local count for the second palette. Form A_R with admissible nonvertices of exact R. For two admissible points of equal raw residue, divide the segment into 3^a steps with a maximal giving integral steps. The points one such step from either end are admissible with two distinct raw residues different from that at the ends. Use these as the rank-four proxies. Every charged R gains two such exact-R identifiers. If A_R meets an old identifier then the nonvertex endpoint and two intermediate points give three distinct identifiers on one line. If the union of A_R and the m old identifiers still has size less than m, then m=4 and the union consists precisely of these three. Start from an old vertex off this line. Replace its location x by (x+2p)/3 using a point p from the three line points of its current identifier. The result is integral, admissible and exact-R. Repeat. A nonzero integral transverse height is divided by three forever, impossible. If A_R does not meet an old identifier the only possible deficit is four old vertices of one identifier with just two exact-R identifiers. Take the two admissible interior points on each diagonal. At least three actual points occur since the diagonals cross only once. Two with the same identifier would give a third exact-R identifier by subdivision. Thus |A_R outside old|≥m−m0, as needed. The same old-star argument as before gives actual payments outside F for all old owners outside F.

### Paying for ordinary binary pairs

Let h_AB count old binary pairs whose midpoint is on exactly A,B. We claim

    h_AB ≤ 3(2−2/M)(w+v).

The prefactor is at least five. Each active site accounts for at most five pairs by the 11-point cap, proving the first three rows by the table. In the last row a fixed vertex has at most two partners. If all sites lie on an old chord, its two old ends and three off-line vertices of a length-two path would give five coplanar old vertices. A vertex on the line cannot have two partners. Therefore that case gives a matching. Otherwise there are exactly three collinear sites. Draw the graph of old pairs with these midpoints. Outside the center line, a component occupies two parallel lines exchanged by reflection through a site, with at most two old vertices on each. It is a path on at most four vertices or a four-cycle. On the line there is at most one edge. At most two four-cycles occur with eleven old vertices, and a path uses at most 3/4 as many edges as vertices. Thus at most floor(3·11/4)+2=10 edges occur, proving the claim.

Use K+K_out(F)≤243 from the involution with a private marker on F. Average over F and then equally over the two palettes. Write C for the four-flat cap. Each private contribution appears 2−1/M times, each pair contribution 2−2/M times, and H contributes H/6 from the first palette's K estimate alone. Consequently

    H + sum h_AB ≤ 6(C−1) − (12−6/M) sum g.

### Private midpoint counts

Let J=12 under C=32 and J=11 under C=33. The latter follows if 24 old vertices in four dimensions have independent cubic rows, as in the written preprint input. For each carrier let h count old pairs with private midpoint on that carrier. The following bounds suffice.

| Family | t | h at most |
|---|---|---:|
| U | 0 | J |
| D | 0,1,2 | 2J, J+5, 0 respectively |
| L | 0,1,2 | 30, 22, 16 respectively |
| T | 0,1,2,3,4 | 3J, 2J+5, 2J+5, J+10, J respectively |

For L the component description of the previous paragraph applies. With two old vertices on the line the graph is a matching. With one, every off-line component has at most three vertices by the plane cap, giving at most 22 edges. With no old vertex on the line there must be exactly three sites by the chord hypothesis. A four-cycle uses the four midpoints of the complete bipartite graph between two pairs on parallel lines. They occupy at least three distinct positions by the sumset bound. Since only three are available, the middle one occurs twice. There are therefore at most six four-cycles by the bound J at the middle site. The edge count is at most floor(3·33/4)+6=30.

For D and T use the following two observations. Reciprocal old extensions 2q−r and 2r−q make both q,r admissible by ordinary trisection, so neither can be active. Furthermore if q and r are both active and 2q−r=z is old, **r must be on the relative boundary of the carrier**. Otherwise write 2q=x+y with old x,y. Then r=x+y−z is integral affine on the carrier vertices and is also a strictly positive average of those vertices, contradicting the unit condition. A boundary site can contribute at most five pairs by the three-flat cap.

These observations prove the D row. For T, draw an arrow from r to q for every old extension 2q−r. If both directions occur on one pair, at most the third site is active. Otherwise there are at most three arrows. With one or two arrows and all sites active at least one site is on the boundary. With three arrows all three unordered pairs occur, so if all sites are active at least two distinct sources are on the boundary. If exactly two are active one arrow joins them, so at least one active site is on the boundary. This proves the table.

### Numerical conclusion

For each nonnegative integer s,

    binom(s,2) ≥ (29s−99)/5

by taking one fifth of the tangent 5s−15 and four fifths of the tangent 6s−21. The nonprivate binary colors thus give at least

    74 + sum (99c−29t)/5

same-color pairs. Here 29·122−99·32=370. The preceding upper bound with all private pairs added gives the necessary inequality

    6(C−1)−74 ≥ sum [(99c−29t)/5 + 11g − h].

For C=32, J=12 each bracket is at least 94/5 by the table. The left side is 112, smaller than 6·94/5. For C=33, J=11 each bracket is at least 99/5, and the left side is 118, smaller than 6·99/5. This contradiction proves the conditional exclusion.

## 4. Range of the same argument

Here are stronger conditional conclusions. Use the same size-or-chord restriction as in Section 3. Every exact singleton and exact pair family has at most three sites or lies on a chord through two old vertices. We can even drop the chord requirement for larger collinear families when the stated graph bounds are known separately. No localization or saturation assumptions are needed for the conditional implications.

1. With caps 2,4,11,33 and at most twelve opposite pairs, n≥121 is impossible.
2. With caps 2,4,9,32 and at most eleven opposite pairs, n≥118 is impossible.

For n≥118 the incidence floor gives 33M≥2n−64+M, so M≥6. For the first version keep the nonprivate bound in Section 3, using W=6. For the second, take a weighted average of 5/8 of the first palette and 3/8 of the second. Thus W=24/5 is the reciprocal of the new weight of H. In either case the result is

    H + sum h_AB ≤ W(243−2n+C) − W(2−1/M) sum g.

To check payment in the second version, it suffices that each h_AB is at most

    (2−2/M)(3w + 9v/5) ≥ 5w+3v.

For a one- or two-site family this follows immediately from at most four pairs per site. For three noncollinear sites and d≤2 the same bound suffices. For d=3 count at most nine pairs in total. Indeed the pairs for any two fixed centers form paths of at most four vertices. Edges alternate the two centers, so every other vertex advances by a constant nonzero displacement, precluding cycles or a fifth vertex by the line cap. Thus on nine vertices each two centers contribute at most six pairs, giving at most nine over all three. In the collinear case the previous argument gives at most floor(3·9/4)+2=8. This proves the payment. The private table now uses J=12 and boundary cap five for the first version. For the second use J=11 and boundary cap four, and improve the L entry at t=0 to 29 because there are at most five four-cycles.

For a binary class of size s with carrier degree sum D_s one has

    binom(s,2) + r D_s ≥ (z+2r)s − y,     y=6z−15,

for (z,r) equal to (6,2), (6,1), (11/2,1), or (11/2,0). At s≥5 use D_s≥2s and the ordinary tangent bound or the half-and-half mixture of tangents at five and six. At s=4 use D_s≥7, at s=3 use D_s≥3 and at s≤2 use D_s≥0. Direct substitution gives the inequality in every case. Also (z,r)=(29/5,0) works by Section 3. Summing over remaining colors gives D_total ≤ CM−sum t for the degrees in those colors. Thus a necessary inequality is

    0 ≥ (z+2r)n − 32y − r CM − W(243−2n+C)
        + sum [yc − (z+r)t − h + W(2−1/M)g].

The following table evaluates a lower bound on its right side. In the last row of each case use the indicated smallest M both in the bracket and as the number of brackets. That is valid since r=0 in these rows and each bracket is positive and nondecreasing in M.

| Caps (3D,4D) | n at least | M | z | r | Minimum bracket at least | Right side at least |
|---|---:|---:|---:|---:|---:|---:|
| 11,33 | 121 | 6 | 6 | 2 | 17 | 40 |
| 11,33 | 121 | 7 | 6 | 1 | 20 | 1 |
| 11,33 | 121 | ≥8 | 29/5 | 0 | 94/5 | 73/5 |
| 9,32 | 118 | 6 | 6 | 2 | 94/5 | 248/5 |
| 9,32 | 118 | 7 | 11/2 | 1 | 15 | 14/5 |
| 9,32 | 118 | ≥8 | 11/2 | 0 | 16 | 69/5 |

Each lower bound is strictly positive. These are conditional population bounds, not an unconditional 117 or 120 theorem. At 122 the four-site interpolation argument forces at least one saturated low-rank family. Below 122, where the quartic quotient has dimension at least five, a four-site family need not saturate that quotient.
