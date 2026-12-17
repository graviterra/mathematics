# A weighted ternary count excludes 123 with the 33-point face cap

Research note, written argument only. No new Lean checks. The key change is to reserve a sixth of a ternary residue for every binary vertex pair whose midpoint lies on at least three carriers. At rank three, a plane containing at most four old vertices can account for at most six such requests. A *strict* local count supplies the extra residue. This removes the eleven/thirteen-carrier estimates, private-color matching, admissibility, slot inequalities and saturation from the proposed 123 exclusion.

## Inputs and statement

Let X consist of 123 vertices of a lattice polytope in five coordinates. Use the full lattice in those coordinates. Assume the following inputs, inherited from the localization argument in nextphase/note/incidence-next.md and weaker flat and cubic caps.

* The carriers are proper faces. Every nonvertex lattice point in the polytope belongs to a carrier. Every carrier has a private lattice site, i.e. a nonvertex on no other carrier. The exposing forms on the six-dimensional homogenization are nonnegative, with any three independent. Write I(x) for the set of carriers through x. Intersections of such patterns are closed under span, and positive convex combinations have the intersection pattern.
* Flats of affine dimensions 1, 2, 3, 4 contain at most 2, 4, 11, 33 old vertices, respectively. No point of a carrier is the center of more than twelve unordered opposite pairs of old vertices. This last bound follows from cubic full support on the carrier. Among thirteen pairs, take twelve. Summing cubic evaluation rows within each pair, in coordinates centered at that point, leaves only one constant and at most ten quadratic entries. A dependence on these sums misses the thirteenth pair.
* Let p_A count the private sites on A truncated at three. At most one carrier has p_A=3. If it has more than three sites, they are collinear. Let e_AB count all nonvertices with pattern exactly {A,B}. Assume e_AB ≤ 3−max(p_A,p_B).

These hypotheses suffice for a contradiction. In particular no 32-point bound or 9-point bound is used. The hypotheses on private and pair sites are substantive. They are not proved in this note.

Write M for the number of carriers, e for the sum of e_AB over unordered pairs, and H for the number of unordered pairs of distinct vertices congruent modulo two whose midpoint has at least three carriers. Write K for the number of residues modulo three of all lattice points of the polytope. For a carrier F let K_out(F) count residues represented by at least one point outside F, and e_out(F) sum e_AB over A,B both different from F.

We prove

    K ≥ 123 + M − 1 + e/2 + H/6,
    K_out(F) ≥ 123 − |X ∩ F| + M − 2 + e_out(F)/2.

## Separate the low-rank collisions

Take the set of all lattice points with the following one exception. If one carrier has at least three collinear private sites, keep only three consecutive private sites there. All lattice points between private sites there are private. Start with the residue modulo three as each point's identifier. Refine this partition until every two distinct points with the same identifier have common pattern of rank at least three.

Here is the cost of refinement. If two points coincide modulo three, the two ordinary interior trisections are lattice nonvertices with pattern equal to the intersection of the endpoint patterns. This pattern is nonempty. If it has rank one, the two trisections are private on one carrier A. For each pair of private sites there is at most one possible unordered pair of endpoints, by reversing trisection. A one-site carrier requires no split, a two-site carrier at most one, and a noncollinear three-site carrier at most three. Isolate one endpoint per offending pair. The cost of each split is charged to a carrier containing the isolated endpoint.

For the collinear exception, all offending endpoints are on its line. Every point strictly between the extremes of the line section of the polytope is private if integral, since the line section contains two distinct private sites and an exposing form vanishing at an interior point vanishes on the section. The retained line points therefore number at most five, with all three line residues present. At most two splits on this line suffice. Perform these first.

At rank two the trisections are exact pair sites on A,B, so e_AB=2 and only one offending pair of endpoints is possible. Charge at most one split to AB by isolating one endpoint, which lies on both A and B. Refinement only separates previously coincident identifiers. All retained private sites and all exact pair sites now have individual identifiers, distinct from every other point's identifier.

After subtracting the costs of refining, the private sites contribute at least M−1, and the pair sites at least e/2. In counting identifiers represented outside F, a split isolating a point on F costs nothing. Thus these net contributions outside F are at least M−2 and e_out(F)/2. No assumptions on the binary colors of the split endpoints are needed.

## Pay each vertex and each high-rank midpoint

Use one token of weight one per vertex, located at that vertex. Use one token of weight 1/6 per pair counted by H, located at its midpoint. A point may host more than one midpoint token. We will assign each vertex a distinct identifier of a point whose carrier pattern is contained in the vertex's pattern. The midpoint tokens can be accommodated by further identifiers at weight at most one per identifier. None of these identifiers are those of private sites or exact pair sites.

When two distinct points have the same refined identifier, their common pattern has rank three or four, since a rank-five common face contains at most one point. For rank r the common face has affine dimension at most 5−r. In particular a rank-four common face of two distinct points is an old edge with two old endpoints, and its interior has that exact rank-four pattern. Two different tokens at the identical point are necessarily two midpoint tokens from different old pairs. The four endpoints are then distinct and cannot lie on an edge, so the midpoint pattern has rank exactly three.

For each rank-three pattern R occurring at a lattice nonvertex, put Z_R = X ∩ (common face of R). Put A_R equal to all refined identifiers of exact-R lattice nonvertices. Every occurrence of such an identifier is at a point whose pattern contains R, by the refined collision property and closure under span. In particular the sets A_R are pairwise disjoint. Reserve these sets, except that each old vertex identifier is used first for one of the vertices at that identifier.

Perform the following two steps.

1. In each occupied token identifier, retain a leader, preferring an old vertex. Compare each other token with this leader. If their common pattern has rank three, charge the losing token to that pattern. In rank four, move the losing token provisionally to an interior point of the common edge, called its proxy. There are at most three original tokens on this edge, the two endpoints and possibly their midpoint. As soon as two have the same identifier, the endpoints, and also the midpoint if present, all have the same raw residue modulo three. At most two proxies are needed on the edge, even if refinement separated some tokens. Use the two points one primitive lattice step from either end. The length in primitive steps is a multiple of three, so these points have different raw residues, both different from the original residue. Both have the exact edge pattern.
2. Consider the leaders and proxies. Keep old leaders. Charge each other token whose identifier belongs to A_R to R. Outside all A_R retain one token per occupied identifier, preferring the original leader when present. Charge every remaining loser to the common pattern of its location and that winner. This pattern has rank three. Indeed a proxy is an edge-interior point, and no other leader or proxy on that edge can match its identifier.

A charge to R always comes from old endpoints in Z_R. For a vertex token this includes the other old endpoint of the original loss, since such a loss was to an old leader. Indeed the patterns of proxies are contained in both original patterns. A vertex token charged via A_R is necessarily a proxy, so the collision with a nonvertex of exact R involves distinct points.

Write m=|Z_R|≤4 and m0 for the number of different identifiers represented by Z_R. The number a of vertex charges to R is at most m−m0. Inside each old identifier, the original losses are edges of a star centered at the leader. The losses charged to R are a subset of the induced stars on Z_R. Each of the at most six midpoint charges is from a different unordered pair in Z_R. A_R therefore suffices if, whenever any charge occurs,

    |A_R ∪ id(Z_R)| ≥ m+1,

or more generally if |A_R outside id(Z_R)| ≥ a+1. No vertex identifier from outside Z_R can occupy A_R. The next section proves this payment bound. Each paying nonvertex has pattern R, which is contained in the pattern of the vertex it pays. Combining this with the refinement costs proves both displayed bounds for K and K_out(F). For the latter, just drop midpoint payments and keep the payments of all vertices outside F, whose paying points necessarily remain outside F.

## The strict local count

Fix a charged R. The common face has dimension one or two, since it has an exact-R nonvertex. Its relative interior has exact pattern R. Every charge concerns at least two old vertices in this face.

If the face is a segment, any charge requires either an old vertex collision or a midpoint. Thus its primitive lattice length is at least two. Its three successive lattice points supply three different identifiers, contained in A_R together with the old identifiers. This suffices for m=2.

For a polygon use coordinates of its saturated planar lattice. First suppose the polygon has lattice width one, so its lattice points lie on the two rows of integral heights 0 and 1. Each refined collision stays within a row. Each original midpoint in the face comes from two old endpoints on the same row, by integrality. Likewise an edge producing a proxy in this face has its two endpoints on the same row. A charged row therefore has two old vertices and has length at least two. Its open segment has exact pattern R. Indeed any rank-three collision used for the charge is within that row, or the row has an exact-R nonvertex when charged through A_R. A proper larger pattern throughout the open segment would preclude both. The charged row yields at least three identifiers among A_R and the old identifiers. The other row contributes its distinct old identifiers. Apply the same argument to each charged row. Each charged row has enough new identifiers for its internal old losses and one more, proving the required bound.

Now suppose the polygon does not have lattice width one. If an identifier in A_R is shared with a vertex, join the vertex to the matching nonvertex. Their segment has primitive length at least three and gives all three line residues in the union. We get two further residues off that line, as follows. Use the primitive direction as horizontal coordinate and integral signed height transverse to it. If there are vertices on both sides, obtain a point at height one on each side. For a vertex at absolute height one take that vertex. For absolute height h≥2 the open triangular cross-section at unit height has length at least 3(1−1/h)>1, so contains a lattice point strictly interior to the polygon. If there are vertices on only one side, the base extends past its nonvertex endpoint, hence has integral length at least four. There is a vertex of height h≥2. At heights one and two obtain either the vertex itself or interior lattice points by the same argument, since for h≥3 even the height-two length is at least 4/3. The two heights give two distinct nonzero residues transverse to the line. Hence the union has at least five identifiers.

It remains that A_R is disjoint from the old identifiers. Each vertex charge has a distinct unordered witness pair of different points having the same identifier and common pattern R. For direct charges use the original loser and leader. For proxy charges use the proxy and winner, or the proxy and an exact-R point in its identifier for a charge via A_R. These witness pairs are distinct. Direct pairs use two old vertices. Proxy pairs contain a unique losing proxy, which cannot be the winner of any other such contest and cannot be an exact-R site.

One witness supplies at least two identifiers in A_R, by taking points one primitive step from either endpoint. Two witnesses supply at least three. Otherwise there are at most two actual exact-R sites, since two distinct such sites with a common identifier would supply all three line residues in A_R. Then the two ordinary trisections of every witness must be the same unordered pair, which uniquely determines the endpoints, a contradiction. Thus a≤2 is covered, including a=0 since A_R is nonempty. If a=3, all four vertices share an identifier. A diagonal then has length at least three and exact-R interior. It gives three line residues. The two other vertices are on opposite sides, so the height-one argument gives two more. This proves the strict count.

## The short global contradiction

Let D be the number of carriers with exactly two private sites and E∈{0,1} the number with at least three. A private site's binary color occurs only on its own carrier, by taking midpoints. Distinct carriers cannot share a private color. A unique private site has a color with no old vertices. Two private sites q,r have distinct colors, each containing at most one old vertex, namely the corresponding one of 2q−r, 2r−q. The exceptional carrier if present has at least two private colors and at most four old vertices of those colors. Indeed they lie in the affine span of its private points by the midpoint argument, and a shortest pair of private points cannot have the same color.

There are at most 32−M−D−E remaining binary colors. In any binary class of size s, the sum of degrees (numbers of incident carriers) is at least 3s−6. This is immediate for s≤3 since each repeated vertex has degree at least one. A degree-one vertex has at most three partners by counting private midpoints, or at most two when those midpoints are collinear. A degree-two vertex on A,B has at most p_A+p_B+e_AB≤5 partners. Thus only s=4 needs comment. Two degree-one vertices would be on the same carrier and give at least four distinct private midpoints. The midpoint between them is distinct from the four cross-midpoints to the remaining two, of which at least three differ. This contradicts the private bound, since the first vertex already has three partners and these cannot be collinear. Thus for s=4 the degree sum is at least seven.

Summing over remaining colors gives

    33M ≥ 3(123−2D−4E) − 6(32−M−D−E) = 177+6M−6E,

so M≥7.

Fix a private q on F. The involution r ↦ −q−r sends each residue represented outside F to an unoccupied residue. Otherwise the integral centroid with q is a nonvertex whose pattern is empty. Consequently K+K_out(F)≤243. Choose F with e_out(F)≥(1−2/M)e by averaging. Our two bounds give

    H/6 + (1−1/M)e ≤ 33−2M.

Each exact pair site can be the midpoint of at most five old pairs, by the 11-point three-flat cap. Thus the total number of same-color pairs with nonprivate midpoint is at most H+5e ≤ 198−12M.

Let b≤D count the two-private carriers where both possible old extensions occur. Such a carrier has at most sixteen old pairs with private midpoint. Indeed no vertex can have two partners there. If x had partners 2q−x and 2r−x, the three vertices lie off the line qr, since otherwise three old vertices would be collinear. Together with the two extensions they give five coplanar vertices, impossible. Thus a matching on at most 33 vertices suffices. Each other two-private carrier contributes at most 24 private pairs, and each unique one at most twelve. An exceptional carrier contributes at most 36, by the cubic bound or, for collinear private sites, by the at-most-two partners per vertex. All same-color pairs therefore number at most

    198−12M + 12(M+D+2E) − 8b = 198+12D+24E−8b.

On the other hand, outside private colors there are at least 123−D−b−4E old vertices. Use binom(s,2) ≥ 5s−15 for each remaining color. The number of pairs is at least

    5(123−D−b−4E) − 15(32−M−D−E) = 135+15M+10D−5b−5E.

The lower bound exceeds the upper by at least

    15M−63−2D+3b−29E ≥ 13M−63−27E ≥ 1,

using D≤M−E and M≥7. This excludes 123 under the stated inputs.
