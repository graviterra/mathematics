# The stabilization problem

[Proof guide](../README.md) · [Clean replay](../REPLAY.md) · [Tetrahedral computation](LARGE_FACES.md)

## The precise question

For fixed dimension $d$, write $w(p,d)$ for the largest size of a labelled configuration in the vector space over the prime field in which a zero-sum list of $p$ labels must be constant. Repetitions are allowed. Write $L(d)$ for the largest size of an intrinsic unit configuration of dimension at most $d$. [Zakharov, Conjecture 1.6](https://arxiv.org/pdf/2002.09892#page=4) asks whether $w(p,d)=L(d)$ for all sufficiently large primes.

The [final theorem](../lean/TetraStereo/Combinatorics/FiveStable.lean) proves the equality for $d=5$. Its two constants are defined by taking suprema of attainable sizes. The supporting [arithmetic results](../lean/TetraStereo/ZakharovLower.lean) justify the extremal interpretation.

On the field side [`Hollow`](../lean/TetraStereo/Combinatorics/EmptySimplexPacking.lean#L24) tests an arbitrary list of $p$ indices. The sum vanishes only for constant lists. Two different indices cannot name the same vector, since choosing one once and the other $p-1$ times would violate this test. The [injectivity lemma](../lean/TetraStereo/Combinatorics/EmptySimplexPacking.lean#L66) makes this precise.

## The geometric definition in Lean

A rational convex combination is the average of a nonempty list. Clear a common denominator and take the corresponding number of copies of each label. Conversely, relative multiplicities are rational convex weights. Equal lengths in a comparison of two such averages suffice, since either list can be repeated.

In [FaceCarrier](../lean/TetraStereo/Combinatorics/FaceCarrier.lean) a face is represented by a set of labels. If an average of labels in the set equals another average, every label of the second representation must also be in the set. This is the facial property for the rational convex hull. In one direction, a supporting affine functional must attain its extremum on every positive-weight term. In the other, the hull of a label set satisfying this property is a face. Indeed, express a point of the hull as a strict rational mixture of two rational points in the full hull and expand both into lists. The property puts both in the smaller hull. Taking single-point averages shows the set contains all labels lying in that face.

Which labels are on the smallest face containing a point? Exactly those that occur in at least one average representing it. To see the hard direction, form the set of all such labels. Given two lists with equal sum and length, take one representation of the point for each entry of the first list. Replace that occurrence by the corresponding entry of the second list. The combined sum is unchanged. So every entry of the second list belongs to the same set. Lean proves this in `facial_carries` and `onFace_iff`.

[LatticePoint](../lean/TetraStereo/Combinatorics/FaceLattice.lean) takes integer coefficients summing to one on those labels. One representation of the point for each label on the smallest face gives a single combined list containing them all. A nontrivial face with an intrinsic lattice point therefore supplies a mixed list and a signed affine combination on its support, with the same mean. This is the forbidden comparison in `UnitConfig`. Conversely, a forbidden comparison supplies a lattice point on a face containing two distinct labels. A common denominator clears the coordinates of the whole rational array.

[FaceVertices](../lean/TetraStereo/Combinatorics/FaceVertices.lean) proves the equivalence for each attainable size. It requires distinct vertices and that every intrinsic lattice point is a vertex. This agrees with the minimal-face convention in [Zakharov’s definition and Claim 2.2](https://arxiv.org/pdf/2002.09892#page=12). The implementation works directly over the rationals.

## Unconditional arithmetic

* `Zakharov.eventual_lower` proves $L(d)\leq w(p,d)$ for all sufficiently large primes, in every fixed dimension. For a fixed configuration, two failures at different primes with the same support and average give a signed integer affine witness by Bézout. The averages lie in a finite box. The proof uses the existing contraction bound to make the two maxima well defined.
* `Zakharov.stabilizes_iff` reduces the whole question to whether **exactly** $L(d)+1$ labels occur for arbitrarily large primes. Restriction of a zero-sum-free configuration preserves its property.
* `Zakharov.dimension_step` proves $2L(d)\le L(d+1)$ using two adjacent layers.
* `Zakharov.edel` proves $42\le L(5)$ from [Edel, Theorem 16 and Lemmas 18–19](https://www.yvesedel.de/Papers/prodfNs.pdf#page=8). It checks the 42 labels directly in the intrinsic model. This uses the five-dimensional construction, without presuming an example of size 21 in dimension four.

For the last proof, translate the coordinates by $-1$. The two-coordinate block is one of two triples. The three-coordinate block belongs to the complementary family of six or eight points. An integral average that has a nonzero entry fixes its entire block. This uses the fact that when a row on a support takes only two integer values, a signed affine combination that equals a positive average forces that row to be constant. In particular, values separated by two still work. Odd total coordinate sum prevents both blocks from averaging to zero. A fixed two-coordinate block determines the family on the remaining three coordinates. Their sum is then odd or congruent to two modulo four, so that block must also be fixed. Fixing the three-coordinate block makes the first two coordinates constant by successive two-value tests. Distinct labels cannot survive.

## From recurrence to a hollow projection

For a fixed number of labels, [PhaseLimit](../lean/TetraStereo/Combinatorics/PhaseLimit.lean) packages counterexamples at arbitrarily large primes into one family. A bounded row on a subset assigns fixed integers to its labels. Modulo the primes it agrees with an affine function on that subset along a fixed nonprincipal ultrafilter. All statements about simultaneous modular choices concern finitely many conditions at once.

[WideBasis](../lean/TetraStereo/Combinatorics/WideBasis.lean) subtracts the value at a distinguished label and takes a basis over the integers. This gives $k$ integer coordinates. A row on the whole configuration is an affine function of these coordinates with integer coefficients. The coordinates remain affinely independent over the prime fields along the filter. [WideProjection](../lean/TetraStereo/Combinatorics/WideProjection.lean) uses a [finite character argument](characters.md) to exclude any integral average with strictly positive real weight on every label.

Above an affine flat of dimension $r$ in the projection, a family of ambient dimension $k+e$ recurs in dimension $e+r$ when the projected coordinates have a rational affine parametrization with $r$ parameters. [WideFibers](../lean/TetraStereo/Combinatorics/WideFibers.lean) proves the bound by extending independent rows over the field and retaining the complementary coordinates. This step applies to repeated labels at the same projected site.

## Why simultaneous lifting matters

A comparison need only agree with rows on its own support. Bounded rows there may be absent from a larger region's row space. The construction accounts for those extra rows. One **gain** on a region is a bounded row outside the rational affine span of the global projection restricted to that region. A second gain is independent even after the first has been adjoined.

* [GeoClass](../lean/TetraStereo/Combinatorics/GeoClass.lean) replaces one missing field coordinate by one integer coordinate simultaneously on every support.
* [GeoClassThree](../lean/TetraStereo/Combinatorics/GeoClassThree.lean) treats two missing coordinates and three regions with one gain each. [GeoClassFew](../lean/TetraStereo/Combinatorics/GeoClassFew.lean) allows arbitrarily many additional regions with two gains.
* [GeoClassPlanes](../lean/TetraStereo/Combinatorics/GeoClassPlanes.lean) treats three missing coordinates and three regions with two gains each.

The normalization reduces the modular choices to a finite collection of systems of integer linear equations with selected matrices required to stay invertible. [GeoClassLift](../lean/TetraStereo/Combinatorics/GeoClassLift.lean) uses the pigeonhole principle to multiply a modular solution by a nonzero scalar and choose small integer representatives. A sufficiently small linear residual divisible by the prime must vanish. [GeoClassMatrix](../lean/TetraStereo/Combinatorics/GeoClassMatrix.lean) preserves the required nonzero determinants by reduction modulo the same prime.

## Lower dimensions

[ThroughThree](../lean/TetraStereo/Combinatorics/ThroughThree.lean) handles one to three dimensions. A nonconstant two-level row reduces to two lower-dimensional problems. A third value in a row forces a second independent row, by separating weights centered on the middle level. When at most one coordinate is missing, the simultaneous lift applies.

[ThroughFour](../lean/TetraStereo/Combinatorics/ThroughFour.lean) reduces a hypothetical failure in dimension four to exactly two bounded coordinates. With at most four occupied sites the population bound on fibers and two applications of doubling would already suffice. With more than four, the [planar theorem](../lean/TetraStereo/Combinatorics/GeoPlane.lean) and the absence of a two-level direction force a doubled triangle. Every corner and at least two side midpoints occur. The triangle has no interior lattice point. A comparison projects to a full side or to a vertex covered by a full side. On each full side, the three levels force one additional bounded direction. The two-height lift finishes the proof.

## What a hypothetical failure must look like

A family of counterexamples at unbounded primes can be restricted to exactly $L(5)+1$ labels. Give each label all its independent bounded integer coordinates. The number of these coordinates, after constants are removed, is the **projection rank**. The theorem $\texttt{five_frontier}$ proves that only ranks two and three can occur. This deduction has no numerical premise.

| Projection | Necessary consequences |
|---|---|
| Rank two | The image fits a doubled triangle. Three corners and at least two midpoints occur. One occupied three-level side admits just one additional bounded direction. Its middle level contains at most eight labels. |
| Rank three | At least eleven sites occur. No nonzero integer linear form takes just one or two values. At least four distinct maximal regions survive after discarding comparisons covered by regions with two gains. |

There are two different counts of supports in rank three. [Parity](../lean/TetraStereo/Combinatorics/WidePatches.lean) gives at most eight maximal supports of positive representations of lattice points. [The lower bound of four](../lean/TetraStereo/Combinatorics/WideObstructions.lean) counts regions maximal for the existence of a bounded row outside the base span, with a surviving comparison. A surviving comparison lies inside a support of the first kind. The two collections need not coincide.

## The exceptional triangle

The [three-dimensional equality](../lean/TetraStereo/Combinatorics/FiveGrid.lean) gives $L(3)=9$. It combines the [nine-label example](../lean/TetraStereo/Combinatorics/GeoPlaneNine.lean) with the spatial classification.

* [WideSecond](../lean/TetraStereo/Combinatorics/WideSecond.lean) proves that nine labels on a midpoint force two extra bounded directions on the side. After the first gain each joint fiber contains at most four labels. At least three distinct values occur over that midpoint. Positive weights on the whole side can average to the median point. The character obstruction then supplies a second gain.
* [GeoPlaneHeavy](../lean/TetraStereo/Combinatorics/GeoPlaneHeavy.lean) derives a lower bound of five on each of the three populations of a side whose midpoint has at most eight labels. [GeoRestrictLift](../lean/TetraStereo/Combinatorics/GeoRestrictLift.lean) compresses this side to dimension four while preserving the row system on every subset. A second application of the planar theorem forces a split into two levels.
* [WideException](../lean/TetraStereo/Combinatorics/WideException.lean) gives side populations $5,8,5$ and two groups of nine. [WidePin](../lean/TetraStereo/Combinatorics/WidePin.lean) shows that a rank-two failure would force $L(4)=21$, $L(5)=42$ and $43$ labels. The corner weights would be $7,5,5$, with opposite midpoint weights $8,9,9$ in that order. These equalities are implications of the hypothetical failure.
* [FivePlanar](../lean/TetraStereo/Combinatorics/FivePlanar.lean) eliminates the exceptional case as well. A row splits the exceptional side into two parts. At the two five-label corners, any common extension of this row through the neighboring planes would produce a third independent global row. Ruling out that extension allows all four patches to lift together. The resulting unit configuration has too many labels.

## What the three-dimensional input must provide

[SolidClassification](../lean/TetraStereo/Combinatorics/GeoSolid.lean) is the following purely geometric assertion. Every full-dimensional hollow integral array with three rows and at least nine distinct sites admits two independent integral affine rows giving a hollow planar projection, or its rows can be recovered by rational affine functions on one of twelve fixed point lists. The lists are numbered 1–12 here, with indices 0–11 in Lean. The [spatial proof](CLOSURE.md#controlling-the-height) supplies this assertion.

* [Any hollow planar projection](../lean/TetraStereo/Combinatorics/GeoThreeCap.lean) of a recurring three-dimensional family bounds it by nine labels. [Three missing](../lean/TetraStereo/Combinatorics/GeoSolid.lean) shows unconditionally that a larger value of $L(3)$ would require a full-dimensional hollow unit configuration outside both alternatives.
* For the twelve lists, Lean checks 5,827 explicit signed-average obstructions and [excludes every selection of ten sites](../lean/TetraStereo/Combinatorics/GeoTenModels.lean). The [search](solid/SEARCH.md) retains 42 candidate nine-subsets. Avoiding these particular obstructions need not suffice to be a unit configuration.
* [Nine rows](../lean/TetraStereo/Combinatorics/GeoNineRows.lean) shows that under the covering assertion, three labels $a,b,c$ can be chosen once for every global row $r$ of any nine-label family in dimension three. The sum of that row is $3(r_a+r_b+r_c)$. The theorem permits repeated indices. [Compression](../lean/TetraStereo/Combinatorics/GeoLineNine.lean) preserves a chosen line coordinate in dimension five, so on three equally spaced sites carrying nine labels in total the endpoint populations must be congruent modulo three.

## From the spatial alternatives to a missing table entry

[FiveSpatial](../lean/TetraStereo/Combinatorics/FiveSpatial.lean) reduced the problem to a projection, the pyramid or the tetrahedron. [FiveTetra](../lean/TetraStereo/Combinatorics/FiveTetra.lean) resolves the projected case and sends every surviving pyramid to the tetrahedron. At this stage the restricted family has 43 through 59 labels. Two intermediate results are important here.

* [Four dimensions at 21 labels](../lean/TetraStereo/Combinatorics/GeoProjectFour.lean) force four independent bounded coordinates. The [small tetrahedron argument](../lean/TetraStereo/Combinatorics/GeoSmallTetra.lean) uses incidence counts and the congruence on nine-label planes.
* A [hollow projection of a rank-three base](../lean/TetraStereo/Combinatorics/GeoProjected.lean) yields the required upper bound even though the two projected rows need not be a maximal base. An exceptional [pyramid](../lean/TetraStereo/Combinatorics/GeoApex.lean) can only survive if a change of coordinates puts it in the tetrahedron.

The tetrahedron has twenty sites. [The actual face theorem](../lean/TetraStereo/Combinatorics/GeoActualFit.lean) extracts a face of mass at least 19 missing from the supplied list. This theorem uses only the centered line tests. It allows all 2,604 oriented entries, including those rejected by the earlier [stronger chart tests](LARGE_FACES.md). Its graph check covers 446 symmetry classes with five possible opposite weights each.

[The edge argument](../lean/TetraStereo/Combinatorics/GeoPairEdge.lean) and [gluing on the required portions of the facets](../lean/TetraStereo/Combinatorics/GeoReducedGlue.lean) rule out a second gain on any original facet. Consequently every facet has at most 20 labels. [FiveReduction](../lean/TetraStereo/Combinatorics/FiveReduction.lean) proves that every large facet of such a family must be the projection of a three-dimensional lift. [The model filter](solid/FILTER.md) leaves models 3, 8, 10, 11 and 12 at 19 labels, and 8 and 10 at 20 labels. Model numbers here start at one.

## Additional arithmetic certificates

* `Zakharov.glue` excludes every witness when the simultaneous lift generates the bounded rows on each relevant support and the restricted Haar obstruction holds. `adjacent_children` justifies splitting a patch along a generated binary row.
* `three_level` derives the possible mass-nine triples from prism identities. `small_triangle`, `large_triangle`, `chart_ten` and `shear` give the population and coordinate inequalities used for the two triangle sizes and model 10. `no_centered_nine` proves the interval obstruction once the geometric section bounds are supplied.
* `chart_three` uses a shorter argument than the original search. In the lexicographic site order of study script `charts.py` the two complete graphs on corner sites are $\{0,4,10,12\}$ and $\{1,3,9,13\}$. Each uses the same six middle sites once. For each block, twice the corner mass plus the middle mass is at most 42, verified on the four corner weights. Adding the two inequalities gives total mass at most 42. The site identification is external to the Lean inequality.
* `Tetrahedron.bound` eliminates size 46 directly. Write $V,E,C$ for the vertex, outer edge-site and facet-center sums, and $F$ for the sum of the four facet masses. Write $E_j$ for the three weights at sites $2e_i+e_j$ with fixed $j$, summed over $i\ne j$. Write $C_j$ for the sum of the three corresponding centers. The centered-line condition gives $3E_j+2C_j\le43$, sharpened to 42 when $C_j\ge10$. Since $F=3V+2E+C$, the identity $9N=3F+3E+6C$ gives $9N\le240+172$. Thus $N\le45$.
* `Tetrahedron.large` shows that at size at least 43 some facet has mass 19 or 20. Otherwise $F\le72$, so $C=2N+V-F\ge14$, making each $C_j\ge10$. The improved column bound then gives $9N\le216+168$, a contradiction.

The inputs for a tetrahedron contain the point caps, the mass and incidence identities, the centered-line hypotheses, and facet masses capped at 20. The formal statements do not assume those properties for arbitrary finite-field point sets.

## Replacing the outer enumeration by three pair matrices

Choose a largest facet of mass $m$, either 19 or 20. The opposite vertex has weight $a$. Along each spoke from a base corner to this vertex there are two additional sites. Record their weights $x,y$ in that order by the index $5x+y$. Each spoke therefore has at most 25 states.

For each oriented base edge, fix the states $(x,y)$ and $(X,Y)$ of its two incident spokes. The remaining unknown of that side facet is its center weight $c$. Its score is

$$
H=2c+x+y+X+Y.
$$

Keep the largest such score among centers satisfying the centered-line tests, the mass cap $m$ and membership in the corresponding lift table when the side has mass at least 19. Enforce the four-site rule on the two spokes. Omit the entry if there is no allowed center. The center choice is local to each side, so these three matrices give a necessary condition even if other plane constraints are ignored.

Each spoke occurs twice in a triangle of three entries. Each center gets coefficient two. An extension of total mass $N\ge43$ must therefore give a triangle of weight at least $2(43-m-a)$. Initially drop entries for which the score plus the unrestricted maxima in the other two matrices is too small. Then repeat the test with maxima constrained to the appropriate shared endpoints. Each deletion is sound because the neighbors of any surviving triangle would have witnessed those bounds. A missing side rules out a triangle.

Starting with 2,580 rows of mass 19 and 24 rows of mass 20, 2,184 pass the base line tests. Permutations of the three corners reduce this to 370 and five orbits respectively. The script verifies orbit closure before choosing representatives. The five possible opposite weights give **1,875 cases**. After the initial deletion and one endpoint pass, 1,873 are gone. A second pass removes both remaining cases, with opposite weight zero and largest-facet tuples $(0,2,0,2,2,4,2,4,2,1)$ and $(0,2,0,2,2,4,2,4,2,2)$.

`Spokes.hit_of_extension` proves the score implication. `Spokes.rejects_sound` proves that any checked list of such endpoint passes certifies absence of a triangle. Bounds use 25 base-32 digits. The verifier explicitly checks each claimed bound on each present entry. `Spokes.hard19_reject` and `Spokes.hard20_reject` instantiate this verifier on the two hard prepared graphs.

The [large-face proof](LARGE_FACES.md) verifies the reduction from the supplied lift records to the graph checks. [WideTetra](../lean/TetraStereo/Combinatorics/WideTetra.lean) constructs the chart from a simplex projection, proves the point cap of four and recovers the total by summing the twenty weights. A valid chart has at most 42 labels. The [actual-family proof](ACTUAL_FACES.md) uses weaker local tests and derives them from the covering assertion. [The seven model checks](CLOSURE.md#seven-projection-checks) prove coverage of every eligible projection.

## Origin of the reduction

The [source archive](../evidence/reproduction.zip) contains the written argument in `study/stabilization.md`. It invokes results about hollow polytopes and lower-dimensional configurations. Relevant sources include [Peng and Wu in dimension three](https://doi.org/10.5281/zenodo.25061344), [Peng and Wu in dimension four](https://doi.org/10.5281/zenodo.25066650), and [Wu and Peng in higher dimensions](https://doi.org/10.5281/zenodo.25068162). The source archive preserves the historical argument and its licenses. The kernel proof includes the spatial classification required here.
