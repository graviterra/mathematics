# Exactly 54 affine types at the 42-point cube maximum

**Theorem for a specified projection.** Take a rational unit configuration in five dimensions admitting a rational rank-three affine projection into the eight corners and six face centers of [−1,1]³. There are exactly **54 affine equivalence classes of sets of size 42** in this family. The equivalence may forget the projection completely.

The [earlier kernel-checked result](https://github.com/graviterra/mathematics/blob/e6fd4bffee59e2d806eb7732c8f4ee22ed4501df/preprints/zakharov/transport-2026-12-15/GEOMETRY.md) proves the maximum 42 for this projection and three points at every site in the equality case. It supplies a witness, and its face method allows four choices at each face. Here we derive the converse and count the classes. This is a written proof with exact finite checks. It uses [Peng and Wu, Lemma 2.1](https://doi.org/10.5281/zenodo.25066650) for the structure of a three-dimensional unit nine. It does not assume that every five-dimensional maximizer admits this projection.

## How to draw every example

Write T = {P₁,P₂,P₃} with P₁ = (0,0), P₂ = (1,0), P₃ = (0,1), and D = (1,1). Over all eight corners take 2T. Over each face center independently take one of four triangles,

    2D − 4T,      2T + 3P₁ − D,      2T + 3P₂ − D,      2T + 3P₃ − D.

The first triangle is called doubled and the other three shifted. The count before taking symmetries is 4⁶ = 4096. All the rigidity is in proving that these choices exhaust the possibilities.

## One diagonal has two readings

Each face diagonal lifts to nine points in three dimensions, with three points at each of the levels −1,0,1 along the diagonal. A fiber is a triangle by the line cap. The nine-point structure theorem supplies three prism corners and three pairs. Each pair has the sum of the two corresponding corners, and all three pair directions agree and are transverse to the corner plane.

The levels of the three prism corners sum to zero because the total of all nine levels is three times their sum. Either all three corners have level zero, or their levels are −1,0,1. Project the prism onto its corner plane along the common pair direction. The level functional is nonconstant on that direction. In the first case otherwise all nine points have level zero. In the second case the average of the levels −1 and 0 is not an allowed level. Thus we can use this projection as the transverse coordinates on the three slices, a common invertible linear change and a shear depending affinely on level.

Write U = {U₁,U₂,U₃} for the centered triangle at the first endpoint, and a,m,b for the fiber centroids at levels −1,0,1. In these coordinates each pair projects to a midpoint of the prism corner triangle.

* With all corner levels zero the two end triangles both consist of the three midpoints. The middle triangle therefore has centered shape −2U and a+b−2m = 0.
* Otherwise the levels −1,0,1 label the corners A,B,C. The three pairs must have levels (−1,0), (−1,1), (0,1), respectively for AB, AC, BC. The projected slices are (A+{A,B,C})/2, (B+{A,B,C})/2 and (C+{A,B,C})/2. All have the same centered shape U and a+b−2m = −3Uⱼ for the label corresponding to B.

These relations survive undoing the shear and the common linear change. In particular, **opposite corners on a face carry translates of the very same triangle**.

## Why every corner triangle agrees

Split the cube corners into two tetrahedra by the product of the coordinate signs. Each tetrahedron has every pair of vertices joined by a face diagonal, hence one centered triangle shape throughout. The two diagonals on a face have the same middle triangle. If the shapes differ, they must be U and −2U after exchanging the tetrahedra. The middle then has shape −2U.

Translate the middle centroid to zero and shear on the face so each diagonal has equal centroids at its ends. In the unequal case the two ends of the first diagonal carry U, the other two ends carry −2U+3Uⱼ for some j, and the middle carries −2U. We exhibit a forbidden average with **all fifteen weights positive**.

Give each corner total weight 1/10 and the middle 3/5. Distribute the 1/5 on the first diagonal uniformly among its three triangle labels, splitting equally between the two ends. On the remaining three sites use total label weights 2/15 for j and 1/3 for each of the other two labels, proportionally to the site weights. The projected average is the center and the transverse average is

    (3/5)Uⱼ − 2[(2/15)Uⱼ + (1/3)(Uᵢ+Uₖ)] = Uⱼ.

This is also an integral affine combination. Start at the center label −2Uⱼ and add the two differences Uⱼ−Uᵢ and Uⱼ−Uₖ at one first-diagonal corner. The unit test forbids it.

When the two tetrahedra agree, both diagonals have the same type. In the shifted case their indices must also agree. Otherwise the two diagonals after centering and shearing carry U−(3/2)Uᵢ and U−(3/2)Uⱼ for distinct i,j and the middle carries U. Give each corner weight t and the middle 1−4t for 0<t<1/4. At every site split these weights in the same proportions t,t,1−2t on i,j,k. The average equals the middle label Uₖ, because

    tUᵢ+tUⱼ+(1−2t)Uₖ − 3t(Uᵢ+Uⱼ) = Uₖ.

Use rational t. This is another forbidden average.

Consequently the sums of opposite corner centroids agree on each square. The difference along a cube edge therefore depends only on its direction, since one can move to any parallel edge by successive square faces. Subtract a single affine function of the three cube coordinates to align all eight triangles, and normalize them to 2T. The two diagonal formulas now give exactly the four displayed options.

## Why all four choices work independently

The odd sum of the three cube coordinates forces a bad average to have a nonzero integral average in at least one of them. That coordinate is fixed at an extreme. Inside the resulting face suppose a remaining projected coordinate t varies. All three levels must occur, since a strictly mixed average cannot be an integer affine combination on a two-valued row. Its average is then zero. In particular there is positive mass at the center and at corners.

Use transverse coordinates x,y and z = 2−x−y. The corner triples are permutations of (2,0,0). For the shifted center, permuting the coordinates allows the shift −D. Both x+t and y+t are odd throughout the support, so the averages of x,y are odd integers. They are strictly greater than −1 because corners occur. Their sum must be at least two, yet x+y ≤ 2 at corners and x+y ≤ 0 at the center.

For the doubled center the triples are permutations of (−2,2,2). Each transverse coordinate has even integral average strictly greater than −2. The three averages sum to two. Hence one coordinate is identically two and the others have zero average. With that coordinate fixed the next coordinate plus 2t is always two modulo four, violating the required zero average under signed integer coefficients.

Thus the projection is fixed. At a single site the three points are affinely independent, excluding a violation. This argument works for every combination of the six choices.

## Recovering the projection from the set itself

Forget the projection and even the point labels. Count the unordered pairs parallel to each direction. The three transverse triangle directions each occur exactly fourteen times, once per fiber. In any other direction take the projected direction. The following list exhausts differences of the fourteen projected sites up to signed coordinate permutations.

* Along a face diagonal there are two lines carrying three sites and two carrying two sites. Each three-site lift consists of nine points in dimension three, so it has at most three parallel chords. Indeed [four chords would exhaust the configuration at eight points](README.md#consequences-for-lattice-configurations). A two-site lift has at most three pairs in the given nontransverse direction. This gives at most twelve altogether.
* A body diagonal or a direction of type (2,1,1) has at most two two-site lines, giving at most six pairs.
* A coordinate axis has four corner pairs and one center pair. With nonzero transverse slope each corner pair contributes at most one, since nonzero directed differences of the same triangle are unique. The center pair contributes at most three. Thus only a pure coordinate direction can reach fourteen here.

Of all directions occurring at least fourteen times, the **only three distinct coplanar directions** are the three transverse ones. Any other candidates are among the three independent coordinate axes in a complementary space. The transverse plane is therefore intrinsic.

An affine equivalence now descends to the quotient, where it permutes the cube by a signed coordinate permutation. The corner centroids are all aligned, so the transverse affine displacement has zero linear part on the cube coordinates. The remaining transverse change permutes the three labels of the common triangle. Conversely all these operations give genuine affine equivalences.

## Counting the classes twice

A signed cube permutation permutes the three pairs of opposite faces and exchanges their ends independently. Permuting the triangle labels permutes the three shifted options and fixes the doubled option. An orbit is thus an unordered triple of unordered pairs of colors from {0,1,2,3}, modulo permutations of the three nonzero colors. There are ten unordered pairs allowing repetition. The identity fixes all 220 triples of pairs. A transposition has four fixed pair types and three two-cycles, giving 20 triples of fixed types and 12 with a two-cycle. A three-cycle has just one fixed type and three three-cycles, giving four triples. Burnside's lemma gives

    (220 + 3·32 + 2·4) / 6 = 54.

As an independent check let M have one row (1,x₁,…,x₅) per point. Form the orthogonal projector H = M (MᵀM)⁻¹ Mᵀ. An invertible affine map multiplies M on the right by an invertible matrix and leaves H unchanged. Relabeling permutes its diagonal. The [exact rational check](check_affine.py) verifies each inverse by multiplication and obtains [54 different multisets of diagonal entries](check_affine.log). Hence all 54 types really are distinct, even under real affine equivalence. This fingerprint need not separate configurations in general.


## How much can ternary coordinates retain?

An affine ternary reading is an affine function taking only the values −1,0,1 on the configuration. Apply every such reading simultaneously. If two labels have identical readings, no number of extra affine ternary coordinates can separate them.

| Distinct signatures among 42 labels | Affine types | Face colorings |
|---:|---:|---:|
| 42 | 2 | 4 |
| 28 | 4 | 288 |
| 14 | 48 | 3804 |

Only the uniform doubled and uniform shifted types admit an injective affine ternary encoding. The four intermediate types have exactly one doubled face, with a shifted color occurring only once on its opposite face. In each of the other 48 types every such reading is constant on each individual fiber. The three cube coordinates separate the fourteen different sites.

The [exhaustive test](check_templates.py) uses the fact that twice each of the five coordinate vectors occurs as a difference of corner labels. All slopes are therefore half-integers even if real affine maps are allowed. Write the numerators as a,b in the transverse coordinates and c,d,e in the spatial coordinates. The width on the corners is

    max(0,a,b) − min(0,a,b) + |c|+|d|+|e|.

This cannot exceed two. Excluding constants and identifying opposite slopes leaves 39 candidates. On every full template an admissible slope has common parity of all doubled values and doubled width at most four. These tests are also sufficient, since we may translate the minimum to −1. The [replay](check_templates.log) tests every coloring. Only the spatial axes give the three-level populations (15,12,15), an independent way to recover the projection.

[Which 22-point subsets force a unique maximum?](EXTENSION.md)
