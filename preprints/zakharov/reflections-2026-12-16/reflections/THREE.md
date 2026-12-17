# A three-dimensional private family

Keep the [global assumptions](README.md) on the exact pair families at 121. Let A be a carrier with at least six private sites spanning a three-flat J. Take it to be the possible saturated family. All other private families then obey the ordinary classification. We show this case is impossible as well.

## At most twenty old vertices on A

Write N for the number of old vertices outside A and U for the number of ternary residues represented by sites outside A. Then N≥101. A smallest positive-volume private tetrahedron has four different binary colors and four different ternary residues, since a midpoint or a first trisection on an edge would give a smaller private tetrahedron.

Use the [exterior argument](OUTSIDE.md) with 28 in place of 27 for the remaining binary colors, including the [tetrahedron surplus](TETRA.md) if necessary. For m other carriers this gives

    31m ≥ 2N−56,    12U ≥ 23N−36·28+26m.

Hence m≥5 and 12U≥1445, so U≥121. But the exterior residues, their reflection at any fixed private site and all four private residues are disjoint. Indeed even coincidence of an exterior residue with a private one violates the integral mean test, by using the private site twice. Thus 2U+4≤243, a contradiction. [Lean](../lean/TetraStereo/Combinatorics/TernaryJoint.lean) proves the private budget for arbitrary finite private lists and the numerical contradiction given the two counting inequalities. Only two distinct private residues are needed for that contradiction.

## At least twenty-one old vertices on A

The old cubic rows on A are independent by the rank-four interpolation input. Apply the [six-site obstruction in a proper slice](../investigation/SIX.md) to a spanning six-set. A plane containing ten selected and old points is impossible since at most five of the six lie on one plane, which contains at most four old vertices. Thus a line contains six points. Precisely four of the selected sites and two old vertices lie on this line, since five collinear selected sites could not span J with one further site. Call the line L. The two other sites p,q are independent modulo the direction of L, taking the origin on L.

There is no third private site off L. Otherwise take it with p,q and any three private sites on L. These six still span J and must have four collinear. That line would have to contain p,q and a point of L, contradicting independence. So the entire list consists of a run on the old chord and just p,q.

Use the [global prices](../investigation/DEPENDENT.md). We have c=4 by bisection and the two colors on the chord. All t old vertices of these colors lie in J, as do the degree-one vertices in the excess groups of other colors. Thus t+E≤9, giving I≥−1. The old pairs centered on the chord form a matching (the two old endpoints and any off-line path of length two would violate the plane cap), so h≤15+2·11=37.

There is no mutual conflict between p and a line site r. Indeed a distinct private line site r' of its color exists because the run has length at least four. If 2p−r belonged to the hull its midpoint with r' would give the new private site p+(r'−r)/2, impossible. The same holds for q. Reserve three consecutive sites and p,q. There are at most two splits on the line and one between p and q, so w,v≥2 and P≥48. With b≥max(0,t−4,2t−12),

    D = 420−30t+5b−5h ≥ 420−270+30−185 = −5.

For M≥6 carriers in total, F=D+(2−1/M)P≥83. The [global arithmetic](../investigation/DEPENDENT.md) requires at most 68 for a survivor with I≥−1, so this last case also fails. Here the global count uses the pair hypothesis even on pairs involving A.
