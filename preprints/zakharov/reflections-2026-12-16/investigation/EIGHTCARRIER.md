# At least eight carriers before paying for a single exact pair

Use the standing hypotheses in SIXCARRIER.md. Each private family may have at most five sites, or lie on a line with at most one additional site, or have six sites in a three-flat with no three collinear. No bound is needed on the number of the last kind. A sufficiently long line can be handled without old endpoints. There is **no assumption on exact-pair pricing**.

Under these assumptions 121 old vertices require **at least eight carriers**. The key is to exclude three repetitions of a degree-two pattern in a binary color of size at least five.

## Three repetitions force a four-point color

Take three old vertices x₁,x₂,x₃ of the same color with the same degree-two pattern AB, and any fourth y in that color. The fourth vertex must meet A or B by the midpoint rule.

If y lies on both carriers, all six midpoints are exact AB. Four noncoplanar vertices give six distinct midpoints spanning three-space with no four collinear. This follows directly in simplex coordinates. It contradicts the six-site lemma in THREEFLAT.md. Thus y always lies in the plane of the first three in this case.

Suppose instead that y lies on A but not B. The three midpoints of the x's are exact AB. Their central reflections about the centroid of the four old vertices are the three private midpoints (xᵢ+y)/2 on A. The latter triangle is transverse to the first since y is off B. They lie in the three-flat of the four old vertices. Any quartic relation among these six sites and the old vertices of A localizes to that three-flat by contraction: a nonzero cubic relation on A would have full support, impossible since the four old vertices are missed. The reflected-triangle argument in PAIRSHIFT.md excludes such a localized relation. Here we do not need a fourth exact site, because localization already holds. But the local rank increment of six sites is at most five, a contradiction. The same proof works on B.

Consequently every other vertex of the color lies in a fixed plane, so the color has at most four vertices.

## Two small sumset facts

Use a bipartite group X,Y of old vertices, disjoint, for which every cross-midpoint is private on the same A. Equal sums in different cells force a collinear triple among the cross-midpoints. Indeed if x+y=x'+y', then x+y' and x'+y are distinct reflections about that sum. No three old vertices are collinear.

Neither (|X|,|Y|)=(3,3) nor (2,4) is possible. In the first case, if the nine sums filled at most five places, the three translates of Y would each have size three. Two can overlap in at most two. More precisely, each pair has overlap at most one since an ordered nonzero difference is unique among three noncollinear vertices. Hence the union has size at least 9−3=6. In the second case two translates of four vertices intersect in at most two places by the line cap, giving at least six sums. This suffices for private lists of size at most five. On a list of six with no three collinear, no repeats can occur, again impossible. For a line with one additional site remove the edges hitting that site. They form a matching. The remaining graph is connected (also for (2,3)), forcing every point on the larger side to lie on one common parallel line, impossible.

For (2,3) at least five different cross-midpoints occur, by the same difference argument. If the midpoint within X is private as well it is distinct from all of them by cancellation. Thus this case is impossible too when the midpoint within X is private, using the same no-three-collinear and line arguments.

## Incidences within each nonprivate color

Let s be its size and D the sum of carrier degrees there. Seek D≥3s−5. At sizes zero through two this always holds. At sizes three and four the only losses have at least two degree-one vertices, as seen by using D≥2s−r for r degree-one vertices. Those vertices have the same unique carrier A. Charge the possible loss to A. It costs at most one for a three and three for a four. All these s old vertices are in the span of the private sites since any triple including the two degree-one vertices has all three midpoints private.

At s≥5 two degree-one vertices are impossible by (2,3) together with their mutual midpoint. With one degree-one vertex, all degree-two vertices contain its carrier A. There are at most three of them. Otherwise take four. No multiplicity exceeds two by the three-repetition result. Divide them and the degree-one vertex into groups of two and three, keeping each equal degree-two pattern in one group. All cross-midpoints are private. For a line plus one site this is already impossible by the connectivity test. For the other types, there are at least eight private edges among the five vertices (only the repeated degree-two pairs may be lost). Among five old vertices at most one pair of edges can have the same midpoint. A repeated sum uses a parallelogram on four vertices, and two different four-subsets would give two planes sharing three noncollinear vertices, contradicting the plane cap. On a given four-subset at most one diagonal pair works. Thus at least seven private sites occur, impossible. With at most three degree-two vertices and one degree-one vertex no loss is needed.

Suppose no degree-one vertex occurs. The degree-two patterns are pairwise intersecting, so they form a star or triangle, each pattern occurring at most twice. Six degree-two vertices in a star cannot occur. Select six and group equal patterns together. Partition the groups into two halves of three unless the multiplicities are 2+2+2, when we take two and four. All cross-midpoints are private. Both cases were excluded above. Thus the only possible loss is a triangle with all three patterns doubled and no degree above three. Charge a third to each of its three carriers. Each such carrier contains four distinct old vertices of this color and at least three private midpoints (the sums of two distinct pairs). At most eight such charges touch any one carrier since the old four-flat cap is 32. Thus the triangle cost at one carrier is at most 8/3. A carrier with only one private site never pays this cost.

## Adding the private colors

For A use c private colors and t old vertices in those colors, with degree sum t+g. Denote by L the total charges from sizes three and four, excluding triangle charges. We show

    5c − 2t + g − L ≥ 6

except for the single-site carrier, where the value is five and no triangle cost applies.

For at least two collinear sites this is immediate from c=2, t≤2 and L=0. In a plane with at least three noncollinear sites, c≥3 and t plus the number of old vertices in charged groups is at most four, by the span argument. This gives at least seven. In a three-flat with at least five colors the same argument uses the cap nine and yields at least seven. In a three-flat with four colors use g≥t−4 as in SIXCARRIER.md, obtaining at least 20−4−9=7.

For five affinely independent sites, a charged size four is impossible by the four private cross-midpoints across the two degree-one vertices and the remaining two. These midpoints form a parallelogram or give three collinear points. Let G count the charged threes. We have g≥t−5 because a repeated private color forces each old vertex in it to have degree at least two. As in SIXCARRIER.md, 3t+6G≤45 by counting in the five three-flats on four sites. The extension count t≤12 follows from proof/FIVE.md §6. Consequently 25−2t+g−L≥20−t−G≥7.

After paying all charges, every carrier supplies at least 10/3. There are 32 binary colors in all. Thus

    32M ≥ 3·121 − 5·32 + (10/3)M = 203 + (10/3)M,

which at M=7 requires 224≥226⅓, impossible. This proves the claim.
