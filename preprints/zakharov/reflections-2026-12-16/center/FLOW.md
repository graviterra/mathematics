# Eleven readings reduce to two circulation graphs

Suppose a rational unit set of at least 43 points in dimension five has eleven nonconstant ternary affine readings, counted up to sign, including five with independent linear parts. A **triangle** is a dependent triple of the chosen linear parts. Assume that no reading belongs to three triangles.

**Then the eleven readings, after changing signs and reordering, are the edge values of a circulation on one of two graphs.** A circulation assigns a value to each directed edge so that the total leaving each vertex equals the total entering it. Five edges supply independent ternary coordinates. Exactly 73 or 75 possible coordinate vectors, respectively, make all eleven values ternary.

This reduction uses the no-three-triangles hypothesis. Excluding that case and bounding unit subsets of the two resulting grids are separate steps.

## Binary enumeration

Use an independent five of the readings as coordinates. The [reading theorem](READINGS.md) makes the eleven linear parts a totally unimodular matrix A with five columns. Every subset of rows has the same rank over the rationals and modulo two, since all minors are zero or ±1. The rows are distinct and nonzero modulo two. Indeed proportional nonzero rows would be equal up to sign, and a nonconstant ternary reading uses the entire ternary range, fixing its constant once its linear part is fixed.

Represent binary rows by the integers 1 through 31, with exclusive-or as addition. The basis is 1, 2, 4, 8, 16. The [enumeration](flow.py) chooses six of the remaining 26 rows and applies two necessary tests.

1. Three distinct rows form a triangle exactly when their exclusive-or is zero. Reject any list in which one row belongs to more than two triangles.
2. For every pair x, y, count occupied cosets of their binary span. There can be at most six nonzero cosets by the [rank-three bound](READINGS.md#counting-directions). Indeed, complete the two readings to a basis and delete their columns in those coordinates. The remaining rows are totally unimodular, and equality up to proportionality of nonzero projected rows is a rank test. The zero coset is occupied by x and y themselves, so occupying all eight cosets is impossible.

Of 230,230 lists, **13,650** pass. Each has six triangles. Seven readings occur twice and four occur once. Make each triangle a vertex, and each shared reading an edge joining its two triangles. Two distinct triangles cannot share two rows because the third binary row is their sum. In the triangle order used by the script this produces 301 distinct labelled graphs. Comparing the edge sets under all 720 permutations of the six vertices gives precisely two types.

| Graph | Shared edges, each written as its endpoints | Labelled graphs encountered | Binary lists |
|---|---|---:|---:|
| 1 | 01, 02, 13, 14, 25, 35, 45 | 151 | 6,930 |
| 2 | 01, 04, 12, 15, 23, 35, 45 | 150 | 6,720 |

Each shared graph is connected. Four vertices have degree two, and two have degree three. Join each degree-two vertex to a new ground vertex 6 by its remaining reading. These counts describe lists passing necessary tests. They do not count unit configurations.

## Why the signs can be oriented consistently

In each triangle the dependence has coefficients ±1. Choose two independent columns of the three rows. Their signed two-row minors give a dependence, whose three entries must be nonzero by minimality. Total unimodularity gives the assertion. The [triangle constant argument](LAYERS.md#an-extra-restriction-at-forty-three) shows the corresponding signed sum of affine readings vanishes identically.

Let B be the six-by-eleven matrix of these signed equations, so BA = 0. Its columns have one or two nonzero entries at precisely the incident triangle vertices. Over both fields B has rank six. In fact take the six columns of any spanning tree of the seven-vertex graph and successively expand at a leaf other than the ground vertex. The determinant is ±1, regardless of the signs.

The columns of B have the same dependence structure over both fields. To see this, the rows of B form a basis of the relations on the rows of A. A six-column submatrix of B is singular precisely when some nonzero relation is supported on the complementary five rows of A. This test is identical over the two fields. Independence of any smaller column set follows by testing whether it extends to a six-column basis.

Choose a spanning tree of the six triangle vertices using shared edges alone. Multiply equations by signs successively along the tree so that each tree column has opposite entries. Every remaining shared edge completes a cycle with the tree path joining its endpoints. Modulo two those cycle columns sum to zero, so they are dependent over the rationals as well. The path columns alone are independent by leaf elimination. Hence the extra column belongs to their span. Every column in that span has entry sum zero, forcing the two entries of the extra column to be opposite too.

Negate individual readings as needed to orient each edge from its smaller endpoint to its larger one. For a ground edge its one entry becomes +1. Add the negative sum of the six equations as the ground equation. The resulting matrix is the directed incidence matrix, and its equations give precisely conservation of the reading values.

## Exact five-coordinate solver

List the seven shared edges in table order followed by the four ground edges in increasing order. Choose the lexicographically first six edge indices forming a spanning tree. In both graphs the free edges in order are 35, 45, 26, 36, 46. They correspond to independent rows of A by the complementary-basis argument above.

For a tree edge directed from u to v, remove it and take the component containing u. Sum the conservation equations over that component. Internal edges cancel. The tree edge value is the total entering on free edges minus the total leaving on free edges. Thus every coefficient is 0 or ±1. The function `matrix(g)` returns the eleven-by-five matrix with the five free rows first and the six tree rows in their original relative order. It checks the full incidence product is zero. Applying it to the 243 ternary inputs and keeping outputs in the ternary range gives the two counts above.

The [replay log](flow.log) includes the two matrices. From this directory run

~~~bash
set -eo pipefail
OPENBLAS_NUM_THREADS=1 python3 -B flow.py | diff -u flow.log -
~~~
