# A proposed upper bound of 121 in dimension five

**Written theorem, 16 December 2026.** Under the interpolation, localization and lattice-counting inputs below, a five-dimensional unit configuration cannot have 122 vertices. Passing to subsets gives $L(5)\le121$. This improves the written bound of 122 in this programme. The geometry and a finite sublemma remain outside Lean. The unconditional bound in the independently replayed Lean development is still 123.

The new ingredients are a [rational normal curve](FIVE.md) controlling large families, a [local tetrahedron calculation](AB/PAYMENT.md) controlling shared markers, and keeping the pairs in colors reserved by private sites. Losing that last term would invalidate the numerical conclusion. [Lean arithmetic](../lean/TetraStereo/Combinatorics/TernaryBudget.lean) · [Exact tetrahedron replay](AB/check_tetra.log)

## Setup and inputs

Assume 122 old labels. Use the affine lattice they generate, identified with the integer lattice. A unit configuration forbids a positive rational average on at least two distinct labels equalling an integer affine combination on that same support. The signed coefficients can include zeros. Thus all labels are vertices. Use the following preceding arguments.

* The [localization note](../nextphase/note/rank-five/four-carriers.md) specifies the two preprints used for interpolation and the caps 2, 4, 9, 32 on affine flats of dimensions 1 through 4. Only localization for one and two carriers is needed. The dimension estimate at 122 for two selected faces is at least $122-2(32-5)=68>42$. On a four-flat at most eleven old pairs have a given center. Indeed the 24 vertices of twelve such pairs would have independent cubic rows by the cited rank-four input. Summing within pairs would give twelve independent rows in at most eleven dimensions, by canceling odd terms about the center.
* The [carrier rules](weighted/weighted-palette.md) say that each lattice nonvertex has a nonempty pattern of maximal marked faces, called carriers. A positive average has the intersection of its summands' patterns. Every carrier A has a private site of pattern A. Exact AB sites have just the two carriers. Write M for the number of carriers.
* The [quartic quotient argument](weighted/stronger-weights.md#2-what-changes-at-122) uses independence of the 122 old quartic rows, leaving dimension four. At most one private family can span the quotient. Call it exceptional if present. By four-site interpolation all other private families have at most three sites or are on a single old chord.
* Apply [the five-site theorem](FIVE.md) to the full private family on A, and also to its union with all exact AB sites for each fixed B. This is where it is essential to use the whole closed family. Every noncollinear exact-pair family of size at least four consists of a tetrahedron of four sites, with a unique private site on each side. Four or more collinear exact AB sites lie on an old chord. Any private family with six or more members is collinear or consists of an old chord and one further site.

## Binary accounting

A color is a residue modulo two. On each carrier, let c count private colors, t old vertices in those colors, b pairs of old vertices within those colors, and h pairs with that carrier's private midpoint. A color of a private site can occur only on that carrier, by taking midpoints. Thus the private colors on different carriers are disjoint. A matching old vertex for site r must have the form $2q-r$ for another private site q. Call this an arrow from r to q. If the color populations are $t_i$, then

$$
 b=\sum_i\binom{t_i}{2}\ \ge\ \max(0,t-c,2t-3c).
$$

The following elementary bounds will also be used for incidences.

* On a line with at least two private sites, all intervening lattice points are private. In the wholly collinear case c is two and t is at most two. A single private site has c equal to one and t zero.
* Three or more collinear sites with just one off the line use three colors. Matching the off-line site to a site on the line would give another off-line site by bisection. Here t is at most four by the plane cap.
* Without collinear triples all private colors are distinct. On three sites t is at most four. On four it is at most eight. If they span three dimensions each triangle permits at most four old arrows by the plane cap and each arrow occurs twice. For coplanar sites the plane cap itself applies. On five sites the [five-site count](FIVE.md#6-exact-pairs-and-binary-capacity) gives at most twelve.

We have **M at least six**. In a remaining color with s vertices the degree sum, counting all carrier incidences, is at least $2s-2$ less any excess of the number of degree-one vertices over two. This holds also at s zero or one. With s at least two all degrees are positive by the midpoint rule. Degree-one vertices in such a color belong to the same carrier whenever there are at least two of them. Their mutual midpoints are private there. Three give three noncollinear midpoints. On an ordinary carrier this requires exactly three private sites and determines the original triangle, so there is at most one excess unit per such carrier. Four would give at least five distinct midpoints since only the two diagonals can have coincident midpoints. On the exceptional carrier there are at most six degree-one vertices per color. Indeed fix one and take its midpoints with the others. There are at most five available sites, or at most two usable on a line plus one off it by the old line cap. Thus the excess there is at most two thirds of the number of such vertices, altogether at most 21 since the carrier contains at most 32 old vertices.

Each private-color vertex supplies at least one incidence. Summing gives at least $180+\sum(2c-t)$ incidences before the excess discounts. Each ordinary carrier contributes at least one after its own discount. An exceptional carrier contributes at least minus two before its possible discount of 21. Thus $32M\ge180+M-24$, as claimed.

## Two ternary counts

Use the [two palettes](weighted/stronger-weights.md#two-palettes) with weights 5/8 and 3/8. Both reserve one identifier per old vertex and one per private or exact-pair site, except that a run on a line is truncated to three consecutive sites. An additional off-line site is retained. Refinement removes collisions whose common pattern has rank one or two. Denote by w and v the net contributions of each family after its split costs in the two palettes, respectively. Negative lower estimates are permitted. Put $P=15w+9v$.

Isolate collinear conflicts first. Charge the owner of the common pattern. A split isolating a point on F does not increase the number of identifiers represented outside F. A retained family marker is outside F exactly when its pattern omits F. The proof of the high-rank payments uses only the separation of low-rank conflicts, unchanged here. High-rank sites are never truncated. In the first palette these payments include one third per midpoint of rank at least three. The second restricts the old payments to admissible points, those expressible as old convex combinations with denominator a power of three. This restriction leaves the reserved markers intact.

For each F the involution about its private marker modulo three gives $K+K_{\rm out}(F)\le243$. Average over F, then over palettes, and multiply by 24. The old payments consume at least $24(244-32)$. Write $H_0$ for the number of old pairs with midpoint of rank at least three, and $h_{AB}$ for those of exact pattern AB. This gives

$$
 5H_0+(2-1/M)\sum_A P_A+(2-2/M)\sum_{AB}P_{AB}\le24\cdot31 .
$$

For remaining colors put $R(s)=\binom{s}{2}-6s+21\ge0$. The [ordinary pair payments](weighted/stronger-weights.md#4-range-of-the-same-argument) apply at M at least six. Their hypotheses concern only the individual pair family and the availability of rank-one splits. In particular a pair family of up to three sites with no collinear triple has no low-rank marker endpoint in an exact-pair conflict. For larger collinear families use their old chord. The [tetrahedral payment](AB/PAYMENT.md) handles the other pairs. Together they give

$$
 5\sum_{AB} h_{AB}\le(2-2/M)\sum_{AB}P_{AB}+5\sum_{\rm remaining}R(s).
$$

Here the surplus is used once. A binary color occurring in several tetrahedra divides its contribution among them. Count all old pairs of the same color, including those of private colors. Since there are 32 colors,

$$
 H_0+\sum_{AB}h_{AB}+\sum_A h_A
 =60+\sum_A(21c_A-6t_A+b_A)+\sum_{\rm remaining}R(s).
$$

Substitute to cancel the remaining-color surplus and multiply by M. The resulting necessary condition is

$$
 \sum_A \left[ M(105c_A-30t_A+5b_A-5h_A)+(2M-1)P_A\right]\le444M. \tag{1}
$$

## Private payments

For a line, keep at most three consecutive sites, giving three distinct residues if three are kept. At most two further retained lattice points lie on that line, at the ends of the section. Thus at most two splits are needed. Two sites alone require at most one split, by reversing trisection. A single site costs no split. A noncollinear triple requires at most three. For these ordinary cases the [parallel-chord count](weighted/parallel.md) and the [earlier private table](weighted/stronger-weights.md#private-midpoint-counts) give the following bounds.

| Family | c | t | Upper bounds on h in order | Lower bound on P |
|---|---:|---|---|---:|
| Single | 1 | 0 | 11 | 24 |
| Two or collinear | 2 | 0, 1, 2 | 24, 20, 16 | 24 |
| Noncollinear triple | 3 | 0, 1, 2, 3, 4 | 33, 26, 26, 19, 11 | 0 |

A wholly collinear exceptional family uses the same estimate. Now consider the possible remaining cases on the single exceptional carrier.

**A line and one point.** With at least four sites on the line there is no cross-conflict by [the off-line lemma](FIVE.md#7-an-off-line-site-cannot-create-a-trisection-conflict). With exactly three on it, only the middle one can conflict with the off-line site q. Indeed for either outer r, the opposite outer r′ has the same binary color. If $2q-r$ is in the hull, averaging it with r′ gives another private off-line site. Thus at most three splits on four retained points suffice in both counts. We have $c=3,t\le4,h\le24+11=35,P\ge24$.

**Four sites without a collinear triple.** Each unordered pair determines at most one conflict, so both palettes have net contribution at least minus two, even if the endpoints are reserved markers. Hence $P\ge-48$. Call a site active if it is an old midpoint. For d active sites we have $h\le11d$. Reciprocal old arrows force both sites inactive because each site is then a trisection of old vertices. An active site cannot have an old convex representation of odd denominator by the [odd-denominator argument](weighted/stronger-weights.md#two-palettes). Consequently $t\le6+\binom{4-d}{2}$ as well as $t\le8$.

Any arrow between active sites forces its source onto the boundary. If $2q-r$ is old and $2q=x+y$ for old x,y, the source r is an integral affine combination of these three old points. Were it interior to the carrier it would also be a strictly positive average on all its old vertices. A boundary source contributes at most four pairs since each lies in its proper face of dimension at most three. Hence at d four with t positive we may take $h\le37$.

**Five sites without a collinear triple.** No exact AB site is possible for any B. Adding even one to the five would violate the six-site result for the combined family. In the second palette every endpoint of a rank-one conflict on A is therefore admissible. A private endpoint would give three collinear private sites, and an exact-pair endpoint on A has just been excluded. Its two trisections are admissible and hence inactive. Thus

$$
 w\ge-5,\qquad v\ge5-\binom{5-d}{2},\qquad
 t\le\min\left(12,10+\binom{5-d}{2}\right).
$$

Use $h\le11d$. At d five, any arrow reduces the bound to 48 by the boundary argument. If t is ten and all sites are active then every unordered pair has one arrow, so at least four sites are boundary sources, giving $h\le27$. The resulting rows are as follows.

| Active sites | Old vertices t at most | P at least | h at most |
|---|---:|---:|---:|
| 0 | 12 | −120 | 0 |
| 1 | 12 | −84 | 11 |
| 2 | 12 | −57 | 22 |
| 3 | 11 | −39 | 33 |
| 4 | 10 | −30 | 44 |
| 5 with t = 10 | 10 | −30 | 27 |
| 5 with 1 ≤ t ≤ 9 | 9 | −30 | 48 |
| 5 with t = 0 | 0 | −30 | 55 |

## Contradiction

Write $A=105c-30t+5b-5h$. For each ordinary row $6A+11P\ge564$ and $A+2P\ge94$. For the remaining rows $6A+11P\ge-150$ and $A+2P\ge-31$. These are the integer inequalities checked by Lean. In particular the private contribution b is essential in the relaxation with c four, t six and h 37.

Since $MA+(2M-1)P=6A+11P+(M-6)(A+2P)$, the left side of (1) is at least

$$
 94M(M-1)+36-31M.
$$

If all carriers are ordinary, apply the weaker estimate to any one. At M six the lower bound is 2,670 against 2,664 allowed. Dividing by $5M$ gives a margin of **one fifth**. The margin in the displayed integer units increases thereafter. This contradicts (1).

[The formal theorem](../lean/TetraStereo/Combinatorics/TernaryBudget.lean) proves that the profiles, the incidence lower estimate and (1) are inconsistent. It does not prove the three inputs from an arbitrary unit configuration. The argument at 121 vertices would have a five-dimensional quartic quotient. In particular the six-site obstruction proved here cannot simply be used again there.

