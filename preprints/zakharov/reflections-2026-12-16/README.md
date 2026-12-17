# Counting vertices in dimensions four and five

**Dimensions four and five • 16 December 2026 • Graviterra with ChatGPT Astra**

## A necessary condition for 121 vertices

[Combining lattice reflections](reflections/README.md) gives a proposed reduction to a specific two-face obstruction. A 121-point set would require at least four noncollinear lattice sites shared by exactly the same two maximal marked faces, outside one already covered tetrahedral case. The proof allows arbitrarily many sites private to a single face. [Lean](lean/TetraStereo/Combinatorics/TernaryJoint.lean) verifies the simultaneous reflection inequality and the final conditional arithmetic. The geometric reduction is written mathematics. The unrestricted bounds are unchanged.

How many vertices can pass the empty-simplex subset test in five dimensions? The [public, kernel-checked result](https://github.com/graviterra/mathematics/tree/e6fd4bffee59e2d806eb7732c8f4ee22ed4501df/preprints/zakharov/endpoint-2026-12-16) gives **42 ≤ L(5) ≤ 123**. The exact number is open. The following results constrain what a larger example could look like.

## Why a four-dimensional face matters

**A proposed proof rules out 32 vertices in dimension four.** When many vertices share a parity, their midpoints have to fit on the boundary. Counting the midpoints alone leaves room for 32. Counting which faces must hold them uses up that room. The proof allows arbitrary rational coordinates.

* [The argument for 31](frontier/THIRTYONE.md) and [local interpolation](frontier/PRIVATE32.md) are written proofs. Lean checks [both numerical contradictions](lean/TetraStereo/Combinatorics/TernaryThirtyOne.lean), conditional on the geometry. An [independent enumeration](frontier/check31.log) gives the same result.
* When each maximal marked face contains exactly one nonvertex lattice point in total, [the sharp maximum is 20](frontier/CARRIERS.md). This uses a separate [finite cap calculation](frontier/check_carriers.log).
* In dimension five, [the four-dimensional estimate gives 114](frontier/FIVE114.md) under an explicit restriction on one- and two-face intersections. The [arithmetic is checked in Lean](lean/TetraStereo/Combinatorics/TernaryFrontier.lean). The proposed [general upper bound remains 121](proof/BOUND121.md). [Investigation of 121](investigation/README.md) records partial arguments and the open cases.

## An exact maximum with one coordinate left free

**Twenty is the sharp four-dimensional maximum when three independent coordinates take only the values −1, 0, 1.** The fourth coordinate can take arbitrary rational values. The proof bounds the possible positions between two supporting planes and checks the remaining alternatives with [7,000 exact cases](width/check_twenty.log). A hypothetical twenty-first point would force the number of independent ternary readings down to two or fewer.

This also bounds a five-dimensional configuration with a binary coordinate and three additional independent ternary coordinates by **40**. [Proof and sharp example](width/TWENTY.md) · [Independent diagonal check](width/check_diagonal.log)

## Forty-two through forty-six on the five-dimensional grid

The [upper bound is now 46](center/BOUND.md) for **any** five independent affine coordinates with values −1, 0, 1. The key is to classify the positions of the points in a large layer and use them to constrain the layers crossing it. The [2,988 exact covers](center/bound.log) give a maximum cost of approximately 46.99914. The proof uses the exact integer inequality.

| Question | Result | Evidence |
|---|---|---|
| How many near-maximal layers are there in the ternary four-cube? | At nineteen points, eight affine classes. At twenty, just two. | [Full census](center/LAYERS.md) and [invariants](center/PROFILES.md) |
| How many readings could a 43-point set have? | At most ten up to sign, provided at least four are independent. | [Flow reduction](center/STARS.md) and [four-coordinate theorem](width/README.md) |
| What if nineteen or more projected sites are doubled? | At most forty points over the ternary four-cube, even with arbitrary rational heights. | [Sharp bound](center/CHORDS19.md) and [kernel-checked obstruction](lean/TetraStereo/Combinatorics/TernaryPadded.lean) |

At 43 points, **any four independent ternary readings** must project onto at least 25 sites, of which at least seven carry just one label. Their integer affine lattice must be the entire four-dimensional lattice. These restrictions hold even when no fifth ternary coordinate exists.

The chapter on [reproduction](REPLAY.md) separates kernel checks from written proofs and exact finite calculations. The numerical upper bounds above rely on the latter.

## Every coordinate system would have to agree on the lattice

**On the five-dimensional ternary grid, the maximum is exactly 42 whenever the points generate a proper integer affine lattice.** That includes every configuration surrounding the center. The [proper-lattice proof](center/FULL.md) uses the four-dimensional result below and [2,548 integer certificates](center/covers5.json). The [checker](center/covers.py) verifies the bounds without an optimizer.

Suppose 43 points did fit. Use any five independent affine functions that read only −1, 0 and 1 on them. **Every choice would have to generate the whole integer lattice.** The resulting matrix of all readings in any such basis has every square minor equal to 0, 1 or −1. There can be at most [ten nonconstant readings up to sign](center/STARS.md). This restriction applies simultaneously to all possible ternary coordinate systems. The unrestricted rational problem also allows sets without any ternary representation.

## How the center enters

On the grid with three choices per coordinate, −1, 0 and 1, the [four-dimensional maximum is exactly 20](center/FOUR.md). The calculation treats all 81 sites. In the halfspace case only four of 980,681,142 layer triples pass the coordinate checks. Each survivor puts ten points in a three-dimensional flat, one too many. [Counts](center/twenty.log)

In five dimensions, **42 is sharp whenever the center is interior to the convex hull**. The [center argument](center/README.md) works more generally whenever the center is absent from the integer affine lattice of the labels. It uses a character of a finite quotient, an estimate on collisions of partial sums and a [finite calculation on the 122 odd sites](odd5/README.md). These upper bounds are written proofs with exact computations. Lean verifies the examples attaining them.

A 43-point example in the ternary grid must place the center on the boundary or outside its convex hull and use all three values of every coordinate.

## A triangle with fourteen independent shape parameters

Put six points above each vertex and eight above each edge midpoint. Every possible violation must occur over just one side. This gives **42 points with fifteen freely chosen gaps**. [Lean verifies the construction](lean/TetraStereo/Combinatorics/TernaryFifteen.lean). On an explicit region one can [recover fourteen independent ratios](triangle/README.md) after any invertible affine change of coordinates.

The [height argument](triangle/COVER.md) rules out adding a rational point anywhere to this family and to family A below. It proves exact coverage in p−1 additions for every odd modulus p ≥ 3 with invertible gaps. A [separate extension proof](odd/SATURATED_BC.md) covers families B and C. These are written proofs of inclusion-maximality. A larger set built differently remains possible.

For the unrestricted problem see the [interpolation constraints on repeated sums](general/GlobalInterpolation.md) and the [exploratory reduction for eleven opposite pairs in four dimensions](general/Antipodal.md). Neither is needed for the grid theorems.

## A second projection with exact maximum 42

Project onto the forty odd-sum sites of the ternary four-cube. The maximum number of labels is **42**, with just **three possible occupancy patterns** up to the signed symmetries of the cube. One pattern allows six independent ratios, one is rigid after height normalization and the last has one free ratio. The proof forces a single height at each site shared by several links. Each link alone can appear consistent while their combined equations are impossible.

[Classification and coordinates](odd/README.md) · [Direct test for rational heights](odd/HEIGHTS.md) · [Upper bound replay](odd/project.log) · [Equality calculation](odd/extremal.log)

**The first pattern supplies infinitely many affinely distinct 42-point configurations.** Choose seven positive half-gaps independently. Ratios of parallel chord lengths recover six of them after fixing scale on an explicit parameter region. [Lean verifies the construction](lean/TetraStereo/Combinatorics/TernarySeven.lean). The projection upper bound and equality classification use written proofs with finite exact computations.

An explicit [coordinate change](odd/SPACES.md#locating-the-edel-example) recovers the project's version of Edel's 42-point set inside the first family. Counting directions of sixteen parallel chords separates all three families even without the projection. [Exact checks](odd/directions.log)

## A proposed general upper bound of 121

The [written 121 argument](proof/BOUND121.md) addresses the general 122-vertex obstruction. Six sites in general position on a carrier force thirteen old vertices onto a [rational normal curve](proof/FIVE.md). A separate [tetrahedron calculation](proof/AB/PAYMENT.md) excludes 58,216 local possibilities by integer identities. Retaining the pairs in reserved colors gives a strict global contradiction, with a margin of one fifth in the tightest calculation.

Lean checks [the sign-change bound](lean/TetraStereo/Combinatorics/TernaryCurve.lean) and [the final arithmetic](lean/TetraStereo/Combinatorics/TernaryBudget.lean). Deriving the geometric and counting hypotheses from an arbitrary unit configuration remains outside Lean. The written proof relies on the cited preprints, the earlier localization and palette arguments and the finite tetrahedron calculation.

## From five coordinates to a small rejection certificate

Take any of the 54 configurations below. Try to add a rational point **anywhere in five dimensions**. At most seven of the 42 old labels already suffice to prove the enlarged set fails. The [certificate generator](plane/cube_obstruction.py) gives two expressions for exactly the same point. One is a strictly positive average. The other uses signed integers summing to one. [Worked example](plane/OBSTRUCTION.md) · [24,576 independently checked identities](plane/check_obstruction.log)

The key is an exact covering threshold. For **every odd modulus p ≥ 3**, the 42 labels have no nonconstant zero sum of length p. But just **p−1** choices with repetition can reach **every** target in five coordinates. No shorter length covers the space. This holds even for composite moduli. Taking the target to be the negative of a new point turns the covering theorem into a prohibition on extension. [Proof](plane/SATURATION.md) · [Construct the summands](plane/cube_cover.py) · [563,568 direct checks](plane/check_cover.log)

Lean proves [the zero-sum property for every coloring](lean/TetraStereo/Combinatorics/TernaryTriangle.lean), including the analogous construction for every odd spatial dimension from three onward. Lean also proves [the general theorem converting sparse coverage to a small obstruction](lean/TetraStereo/Combinatorics/TernaryLocalCover.lean). The all-modulus covering construction that connects them is a written proof with exact computational tests. A larger configuration avoiding all these templates remains possible.

## A complete classification for one projection

Project to the eight corners and six face centers of a cube. In this family 42 is the maximum, with three points over each site. **There are exactly 54 ways to achieve it, even if we forget the projection and allow every invertible affine change of coordinates.** Every example can be drawn by choosing one of four triangles independently at each face center. [Classification and proof](plane/CLASSIFICATION.md) · [Exact affine fingerprints](plane/check_affine.log)

Only **two of the 54 types** retain all 42 points under affine ternary encoding. Four retain 28 distinct signatures. In the other 48 types every affine ternary reading collapses each triangle to a single value. [All 4,096 choices tested](plane/check_templates.log)

**For 33 types we can erase twenty points and force all twenty back.** The remaining 22 points rule out any rational extension past 42, even without restricting where the new points project. Exactly one completion reaches 42. [The 22-point argument](plane/EXTENSION.md)

The maximum and site counts use the earlier Lean result. The classification and reconstruction are written proofs with separate exact computations.

## What one reflection changes

A nine-point prism fills three coordinates over a prime field with p−1 choices. Replace one copy by its negative. For equal heights **exactly one target disappears**. The [complete signed-sum classification](plane/SIGNED.md) finds a second possible missing target at the height ratio 2:1:1. An [independent finite replay](plane/check_signed.log) covers 747 symmetry-reduced cases over six primes. The classification leads to [sharp extension bounds of 20 and 40](plane/TWENTY.md) for two specified arrangements of parallel prisms. Lean separately checks a [twenty-point construction with six independent heights](lean/TetraStereo/Combinatorics/TernaryCube.lean).

## A direction can run out of room

Pick one direction in a four-dimensional unit configuration. How many parallel segments between vertices can it contain? **Nine, with the lengths prescribed independently.** If all nine occur, their eighteen ends are the entire configuration. Even one more point anywhere in the four-dimensional space would break the test.

* [Lean proves the exact maximum](lean/TetraStereo/Combinatorics/TernaryCollapse.lean) and [the converse construction](lean/TetraStereo/Combinatorics/TernarySharp.lean). Collapsing a family of parallel two-point fibers preserves and reflects the unit test in every dimension. The maximum number in dimension d+1 is L(d).
* [The planar sum theorem](plane/README.md) explains how to discard two coordinates. In a prime grid, the sum of p−1 four-point sets in general position misses at most one point. A final choice of any two distinct points fills the grid. Lean proves the [polynomial coefficient criterion](lean/TetraStereo/Combinatorics/TernaryHoles.lean). The moment argument, the geometric application and the [52-pair midpoint bound](plane/MIDPOINTS.md) are written proofs.
* [A nine-point prism fills three coordinates in exactly p−1 additions](plane/PRISM.md). This written theorem gives the rigidity at eighteen vertices above, using the rank-three structure theorem cited there. In five dimensions, nine parallel planes containing four vertices each force **every other parallel plane to contain at most one**. Any example reaching 42 this way needs at least six additional singly occupied planes. Four translated copies of a fixed prism in distinct parallel three-flats exhaust the configuration at 36 vertices.

See the [planar tests](plane/check_plane.log) and [prism tests](plane/check_prism.log) for independent small-prime checks. The fixed-prism theorem leaves open arbitrary changes of orientation between summands. No claim of historical priority is made.

## Why keep a collision?

Record the five remainders when each coordinate is divided by three. Two vertices with the same record give us a new opportunity. Both points one third of the way along their segment are lattice points. Each lies on exactly the marked faces that contain both ends. Repeating this construction can sort out collisions while preserving information about which faces a point came from.

The trap is to allocate replacements one face intersection at a time. An intersection with four original labels can run short. A vertex whose choices all lead to the same intersection can bring in an extra record from a larger set of faces. Different intersections cannot claim the same extra record. Counting these choices gives [Hall’s marriage condition](lean/TetraStereo/Combinatorics/TernaryHall.lean), hence a [simultaneous matching](lean/TetraStereo/Combinatorics/TernaryMatch.lean). The proof keeps one original vertex in each occupied class and gives each remaining vertex a fresh class.

**Lean checks a numerical application on actual lattice configurations.** Select original vertices by their binary colors, subject to [the precise restriction on repeated low-cardinality patterns](proof/MATCHING.md). Let S count the selected vertices and U the maximal supports with exactly one private point. If U is positive, the [matching and reflection theorem](lean/TetraStereo/Combinatorics/TernaryLimit.lean) gives

* **S + U ≤ 138** in a hollow unit configuration.
* **S + U ≤ 137** if one of these supports has at most 32 vertices.

The theorem builds its own representatives and routes. The color restriction can fail even on a four-vertex example. These inequalities alone do not rule out 123 vertices.

## The chord restriction in dimension five

Assume the sharp flat and opposite-pair caps. For each exact one- or two-carrier pattern require at most three nonvertex sites or confinement to a chord between original vertices. The [first exception count](proof/weighted/exceptions.md) gives 116. The [parallel-chord argument](proof/weighted/parallel.md) improves this to **115** by charging stars and cycles against the same supply of parallel chords.

Lean verifies the [pointwise inequalities](lean/TetraStereo/Combinatorics/TernaryChords.lean) and the [final numerical certificate](lean/TetraStereo/Combinatorics/TernaryTight.lean). The geometric construction of its hypotheses remains written work. The numerical witness at 115 used the four-flat allowance of 32. The [revised calculation](frontier/FIVE114.md) rules it out when that allowance drops to 31.

The [draft exclusion of 123](proof/README.md) and [alternative weighted proof](proof/weighted/weighted-palette.md) propose a general upper bound of 122. At 122, the [four-site interpolation argument](proof/weighted/stronger-weights.md#2-what-changes-at-122) would force a private family or an exact-pair family to span all four dimensions of the quartic quotient. The [121 argument](proof/BOUND121.md) treats these families separately. The [rank-four notes](proof/four/CONTACTS.md) and [prismatic nine](proof/four/NINES.md) are supporting written work.

## The search for 43

In the specified three-layer construction with eight middle labels, [two independent width-one readings](lower18/DOUBLED_SQUARE.md) force at most twenty labels on that side. With [one such reading](lower18/ONE_WIDTH.md), normalize its middle values to zero and one. The [overrun argument](lower18/DISTANT.md) bounds every outer cross sum in that reading between −9 and 11. The final enumeration rejected 37,090 projected pairs. These are written reductions with exact finite tests. Short overruns and triangular projections with no width-one direction remain open.

[Reproduction instructions](REPLAY.md) · [Kernel replay of the first 47 modules](evidence/delta.log) · [Triangle replay](evidence/fifteen-replay.log) · [Matching theorem scope](proof/MATCHING.md) · [Chord replay](evidence/padded-replay.log) · [File checksums](SHA256SUMS)

