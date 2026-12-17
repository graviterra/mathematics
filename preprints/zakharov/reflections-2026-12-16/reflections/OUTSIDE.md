# Putting every private reflection to work

**Proposed exclusion at 121 vertices.** Use the unit configurations, lattice, interpolation and carrier hypotheses of [the 121 argument](../proof/BOUND121.md) and the proposed [four-flat cap of 31](../frontier/THIRTYONE.md). Let A be a carrier. Suppose

* the private sites of A span four dimensions **modulo three** in the generated affine lattice,
* no other carrier's private sites span the five-dimensional quotient of quartic evaluations modulo the old vertices, and
* for each pair B,C of carriers different from A, the sites with pattern exactly BC number at most three or are collinear.

Then 121 vertices are impossible. **There is no size restriction on A's private family or on exact pairs involving A.** The second assumption holds if A itself spans the quotient, by the [two-saturation argument](../proof/weighted/stronger-weights.md#2-what-changes-at-122), which uses only localization, a third carrier and full spanning. At 121 the two-carrier dimension estimate is still at least 121−2(31−5)>42.

This is a written proof with finite calculations. [Lean](../lean/TetraStereo/Combinatorics/TernaryJoint.lean) proves the simultaneous reflection inequality for represented sites, and separately checks the numerical implication from the stated counting inequalities. The interpolation, costs, graph bound and geometric passage between those two statements are outside Lean.

## Two counts of the same residues

A site is any lattice point in the hull. Write T for the residues modulo three represented by sites **outside A**, U for their number, S for all occupied residues and Q for the private residues of A. Every nonvertex has a carrier, a maximal face containing a nonvertex lattice site in its relative interior. The carrier set of a positive average is the intersection of the contributing sets. A private site belongs to only one carrier. So an integral mean of a private site of A, a site outside A and any third site is impossible. In particular

$$
 S\cap(-Q-T)=\varnothing.
$$

This is one forbidden union. Counting each reflection separately misses the size of that union. By the [reflection graph](ISOREFLECT.md) we have U≤105. Moreover at U≥103 there is a parallel layer of 81 residues with at least 79 in T, and outside this layer at most 24 in T. The layer is disjoint from A modulo three. A [second search](isoaudit.py) builds the complement graph and bounds clique size by coloring. Its [counts](isoaudit.log) agree.

We next show U≥103, independently of the graph. Write N for the number of old vertices outside A, so N≥90. Let m be the number of other carriers. The following counting argument only requires **five private binary colors on A** and the last two assumptions, so it still applies in certain cases of rank loss modulo three. Five colors follow already from real affine dimension four, by bisecting an edge of equal color in a private simplex of minimum positive volume. The midpoint would be private and decrease the volume.

## Incidences outside A

For each other carrier B let c be its number of private binary colors. Within those colors count the exterior old vertices t, their unordered same-color pairs b and the excess g of their total carrier incidences over t. A color used by a private point can occur only on its own carrier, by the midpoint rule. Thus the private colors on different carriers are disjoint. If k binary colors remain, including unused ones, then

    k + Σc ≤ 27,      b ≥ max(0,t−c,2t−3c).

In a remaining color let s count exterior old vertices and p their unordered pairs. Its incidence count is at least 2s−2 less any excess of the number of degree-one vertices over two. Indeed at s≥2 no vertex has degree zero by the midpoint rule. All degree-one vertices of one color have the same unique carrier and their mutual midpoints are private. Charge this excess to that carrier and sum its charges as e. We use

    2c−t+g−e ≥ 0.

Here are the details using the [nonsaturated family classification](../investigation/REDUCTION121.md). A singleton has t=e=0. A collinear family has t≤2 and e=0. For a family spanning a plane, t+e≤4 by reflection and the three midpoint identities. The old vertices of the private colors and of every excess triangle lie in the plane and are distinct. For five sites in a three-flat with no old vertex both terms vanish.

For four or five independent sites, each matching vertex is an extension 2qᵢ−qⱼ of color j. In a repeated such color, each old vertex has degree at least two, since its midpoint with another would otherwise be private, impossible by independence. Thus t−g≤min(c,t). Four degree-one vertices of a color give at least five distinct private midpoints in a three-flat, impossible here. Hence e counts triangles, at most three for four sites by the three-flat cap of nine. For five sites count on each of the five three-flats of four sites. Each matching old vertex occurs on three, and each triangle contributes three vertices on each of two, so 3t+6e≤45. This implies min(5,t)+e≤10. See also the [refinement](../investigation/REFINED.md).

Consequently

    31m ≥ 2N−2k−Σt+Σg−Σe ≥ 2N−54 ≥ 126,

so m≥5.

## Counting only what stays outside

Use the [two counts](../proof/weighted/stronger-weights.md#two-palettes) and [high-rank assignment](../proof/weighted/weighted-palette.md). Start on the whole polytope. Refine residues at intersections of rank one and two. Write w and v for a family's net number of markers after the cost of these splits, respectively in the full and admissible counts. Reserve no private or pair marker involving A. Split every offending pair of common pattern containing A by isolating one endpoint. This cannot increase the number of identifiers represented outside A. Other splits cost at most one each. For collinear lists reserve just three consecutive sites when there are more, omitting the rest even when admissible. The trisections needed at rank three or higher are never omitted.

Restrict the resulting assignments to exterior owners. An old assignment uses a point whose pattern is contained in the old vertex's pattern. The same holds for midpoint payments relative to the midpoint's pattern. Leaders can use their own location, a proxy lies on the open segment, and a loss charged to a common intersection uses a point of that exact pattern. Thus none of these payments moves back to A. This also works for old payments exterior to **two** specified carriers by splitting on either one without exterior cost.

Average the two counts. Each exterior same-color pair centered on at least three carriers receives weight 1/6, since it receives 1/3 in the full count. For exact BC families outside A, the number of pairs centered there is at most 3(w+v). For one or two sites both nets are at least one, and at most four or six pairs occur (the union of two matchings with distinct centers consists of paths on at most four vertices). For three noncollinear sites with d active centers, the bounds w≥0 and v≥3−binom(3−d,2) suffice. There are at most 0,4,6,9 pairs respectively for d=0,1,2,3, by adding the two-center bounds. For three or more collinear centers see [the line argument](SEVEN.md). In each case the net v alone is nonnegative.

For a private family on B let h bound the number of old pairs centered there, including pairs with endpoints on A if desired. We obtain

    6U ≥ 6N + Σp + Σb − Σh + 3Σ(w+v),

where the last sum now runs over the m private families only.

## Private families cost at least 26

For every such family the required estimate is

    36c − 11t + 2b − 2h + 6(w+v) ≥ 26.

The [integer check](exterior_prices.py) uses the [small family bounds](../proof/weighted/parallel.md), [four-site analysis](../investigation/FOURPAY.md) and [five-site analysis](../investigation/FIVEPAY.md), deleting only the two saturation ranges in the last table. Five in a three-flat without old vertices use t=0, with the same bounds on net reservations since every four are independent. Each tabulated total number of matching old vertices is an upper bound on the exterior number t. The [output](exterior_prices.log) minimizes over all smaller t as well.

For a line and one additional site q we need a slightly stronger estimate. Here c=3 and w+v≥2 by the four-site calculation and the old-chord case of [the classification](../investigation/REDUCTION121.md). Always h≤24+11. With four or more sites on the line the two old ends make all centered pairs on that line a matching and h≤15+11. The same holds with two old ends for exactly three sites.

For exactly three collinear sites and at most one old point on their line, assume at least three old vertices of private colors. Off the line they are either 2r−q for a line site r (at most two), or 2q−r with r the middle site, by the bisection argument of the four-site calculation. If the latter occurs and r is interior in B, q cannot be an old midpoint. Otherwise r would be integral affine in the old vertices of B. If r is on the boundary, all three line sites are on that boundary and contribute at most four pairs apiece. These cases give h≤24 or h≤12+11. In the remaining case exactly one old point is on the line and two distinct extensions from q occur. If q is interior, neither target can be active by the same integral affine argument, so h≤22. If q is on the boundary we have h≤20+4. Thus 27 at three and 26 at four are safe upper bounds.

Double the exterior inequality and use 2p≥11s−36 (the difference is the square of s−6). Since Σs+Σt=N we conclude

    12U ≥ 23N − 36·27 + 26m ≥ 1098 + 26m.

## The dense layer is impossible

We have U≥103, U≤105 and therefore m≤6. Choose one actual exterior representative per occupied residue in the dense layer, of size a≥79. For each representative x, at least 2a−81 residues y in that layer have −x−y occupied there, using residue notation. Except for the constant triple, the integral mean is a nonvertex and forces a common carrier. Hence the carriers through x must cover at least 2a−82 other residues.

For each of the m carriers take a primitive integral exposing equation. Modulo three it meets the layer in at most 27 points unless its hyperplane is that very layer. Without such a coincidence, every representative needs at least three carriers, so 3a≤27m, impossible.

In the exceptional case take a private marker of the coincident carrier D. It lies in the layer. At least 2a−81 residues in that layer have **all** their representatives on D by reflection about the marker. Therefore at most 24+81−a residues are represented outside both A and D. Yet the second count restricted to those exteriors gives at least N−31−5(m−1) such residues. Indeed each remaining private family has v≥−5, and each remaining exact pair has v≥0. This lower bound is at least 34, whereas the upper bound is at most 26. This completes the proposed exclusion.

The argument uses no localization to a single side of a shared marker. Such a shortcut would require extra justification since localization retains every carrier of a selected nonvertex.
