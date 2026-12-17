# Private chords in the parity budget at 123

This is a written extension of the inequalities in [thirteen](../nextphase/note/thirteen.md) and [hex](../nextphase/note/hex.md), assuming their geometric and interpolation inputs. The four-dimensional cap used here is **32**. This argument imposes no rank condition on the family of exposing forms.

Use the terminology of [eleven](../nextphase/note/eleven.md). An old point is an original vertex. All nonvertex lattice points with a single carrier A are called private to A, even if they lie on its relative boundary. A pair site has exactly two carriers. Each carrier has a relative-interior private point. The number of pair sites on A,B is at most 3 minus the larger of their numbers of private sites, with each number truncated at three. At most one carrier has three or more private points. If it has at least four, all its private points are collinear on a chord joining two old points.

## The cases covered

Call a carrier ordinary for this note if it has one private point, or satisfies one of the following conditions.

1. Its two private points are the trisections of a segment with old endpoints.
2. It has at least three private points on a line containing an old point.
3. It has three noncollinear private points, two of them convex averages of old vertices with odd denominators.
4. It has three noncollinear private points and, cyclically, all three points 2q₂−q₁, 2q₃−q₂, 2q₁−q₃ are old.

Then the following conclusions hold.

* If all carriers are ordinary, there are at least fifteen carriers.
* If all are ordinary except one with precisely two private points, there cannot be thirteen carriers.

No assertion about other exceptional carriers is needed for these two conclusions. The reduction to these cases from a count of ternary residues is a separate step.

## Local restriction on private contacts

Fix a binary color (the residue modulo two). Consider only old points and pair sites in the color. For each such point w and each ordinary carrier A, **at most one other such point has midpoint with w private to A**.

For a unique private point the assertion is immediate. When private q is the trisection of old x,y, no old pair u,v can have midpoint q. Indeed, choosing the orientation appropriately,

    q = (2x+y)/3 = (u+v)/2 = 2x+y−u−v.

Averaging the two positive representations gives a strictly positive average on their union. The last expression is a signed integer affine combination on the same union. This violates the subset test for a unit configuration. The same argument applies to any positive average with odd denominator m by subtracting (m−1)/2 times the two-point sum from the numerator of that average. In case 3 at most the third private point remains a possible midpoint. There is no pair site involving this carrier.

In case 4 write a = 2q₂−q₁, b = 2q₃−q₂ and c = 2q₁−q₃. Then 7q₁ = a+2b+4c, and cyclically. If q₁ were an old midpoint, subtracting three times the sum of the two old points from this expression would represent q₁ as a signed integer affine combination. As before the average of the two positive representations on their union violates the subset test. No pair site involves this carrier.

In case 1, write the two private points as q,r. If z,t are distinct partners of w, at least one, say z, must be a pair site on A,B. Indeed even when w itself is a pair site, if z,t were both old, orient the chord as x, q = x+d, r = x+2d, y = x+3d with z+w = 2q and t+w = 2r. Then d = (y−x)−(t−z) belongs to the difference lattice of A. Both private points are in its intrinsic affine lattice, including its relative-interior marker, impossible. The midpoint of z,t is q+r−w. It lies on A and cannot be q or r, since w is neither private point. Thus this midpoint is another pair site on A,B, impossible by the one-site bound there.

In case 2 no pair site can involve A. First suppose the line contains two old points x,y. If old w has two distinct old partners z,t with both midpoints on the line, either w is on the line, giving three collinear old points, or all of w,z,t are off it. In the latter case x,y,w,z,t are five distinct old points in a plane, impossible. If just one old x is on the line there must be exactly three private points. All lattice points strictly between x and any of these are private to A by the intersection rule. Extremality of x puts all three points on one side, so they are x+d,x+2d,x+3d in order. The middle one is in the relative interior of A because at least one of the three is. If two different private points are old midpoints, the difference lattice of the old points of A contains 2id and 2jd for distinct i,j in {1,2,3}, hence 2d. This puts the middle point in the generated affine lattice of A, a contradiction.

## Private colors and slot counts

Colors containing private sites of different carriers are disjoint by the midpoint rule. A point p of a private color matching q on A belongs to A. If p is not itself private, then (p+q)/2 is a different private site on A, so p is a reflection of one private site in another.

* Delete the color of a sole private point, which contains no other lattice points.
* In case 1, the two private colors are distinct, and the only other points matching them are respectively the two old endpoints. Group these colors into one slot of size two.
* In case 2, consecutive lattice points on the private segment give exactly two private colors. Every old point matching either lies on the line. Combine both colors into one slot of size at most two.
* In cases 3 and 4, three noncollinear private points have three different colors. All matching old points lie in their plane, hence at most four occur. Count the three colors together as two slots.

None of the grouped colors contains any pair site, by reflection in case 1 and the pair-site bound in cases 2 through 4. Thus each carrier accounts for a net loss of one binary color. Unused colors are retained. In each group of l slots put n equal to its number of old points, D equal to the sum of their numbers of carriers, and w = D + 8l − 4n. Since n ≤ 2l and D ≥ n, we have w ≥ n. In particular the grouped slots satisfy the summed inequality below even with H set to zero. Partners in different binary colors are never counted.

## Summation

For ungrouped slots retain the notation of [thirteen](../nextphase/note/thirteen.md#further-refinement-excluding-fourteen). The local hypothesis concerning single private points in the ordinary-color estimates is exactly the restriction just proved. In particular it applies also when the fixed point is a pair site, when ruling out three edges of a star and when matching vertices to pair sites. At an old vertex the private contact on a specified carrier can be used only once. None of the degree-three or degree-four estimates needs a common midpoint for disjoint pairs. The bounds on the numbers of pair sites are unchanged or stronger. Consequently equation (3) of that note applies:

    n + 2e + (2/3)u ≤ 1 + w + (2/3)H + ε.

Here e counts pair sites, u counts those unique on their carrier pair, H counts pairs of old points meeting on exactly two carriers in this binary color, and ε charges the specified ten-vertex exception. For groups the constant is l instead of 1. The global matching bound ∑H ≤ ∑(3e+u) still holds, and ∑ε ≤ 4 for at most fourteen carriers. At 123 vertices ∑w ≤ 32M + 8(32−M) − 492. Thus M ≤ 14 would imply

    123 ≤ (32−M) + 32M + 8(32−M) − 492 + 4 ≤ 122,

which proves the first assertion.

With one further, genuine two-private carrier, reserve its own two colors as one special slot in [hex](../nextphase/note/hex.md#parity-slots-and-the-budget). Its ordinary-color inequality applies with just this one possible source of doubles. In particular two genuine double carriers cannot share a pair site. All other carriers satisfy the single-contact property and the grouped slots satisfy the stronger estimate above. The special-slot estimate B−P ≤ 37/3 of that note suffices. At M = 13 the resulting bound is

    123 ≤ 19 + 76 + 4 + 18/3 + 37/3 = 352/3,

again impossible. The sharper special-slot estimate from the equal-displacements lemma is unnecessary.

## A transitive variant

For three noncollinear private points put xᵢⱼ = 2qⱼ−qᵢ. Suppose xₖᵢ, xᵢⱼ and xₖⱼ are all old and y = 3qₖ−qᵢ−qⱼ belongs to the hull. Then this case is impossible. First qᵢ = xₖᵢ−xₖⱼ+xᵢⱼ and qₖ = 2qᵢ−xₖᵢ, so qₖ belongs to the intrinsic affine lattice of the carrier. Also 4qₖ = xₖᵢ+xₖⱼ+2y. All three terms are on the carrier by its face property. Thus qₖ is in the relative interior of a triangle spanning the plane of the three private points. A proper supporting hyperplane of the carrier at qₖ would contain that plane, hence also its relative-interior private marker, impossible.
