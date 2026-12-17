# Reading histograms classify the two largest sizes

**For unit sets in the ternary four-cube, there are eight affine classes of size 19 and two of size 20.** In both sizes, the frequencies of the values of all ternary affine readings determine the class. The same calculation determines exactly which four-dimensional affine flats in the ternary five-cube can hold 19 or 20 unit labels.

The [census](census.py) gives the [signed-coordinate representatives](orbits.json). The [integer checker](profiles.py) takes those representatives as input. The [replay](profiles.log) uses one-based orbit numbers in file order, starting again at each size. These are finite computations with a written proof.

## Which measurements suffice?

A reading is a nonconstant affine function with values in {−1,0,1} on the set. Count it once up to overall sign. Its histogram records the three multiplicities in that order, with the smaller extreme count first. Every reading uses all three values, since each level holds at most nine labels by the three-dimensional bound.

The complete invariant here is the **multiset of histograms**, including repeated histograms. Composition with an invertible affine map transports all readings bijectively, so affine equivalence preserves it. Conversely, the tables below distinguish all affine classes in this census.

### Twenty points

All readings of all three signed-coordinate representatives have histogram **(6,8,6)**. The first two representatives have seven readings each, and the third has four. In the coordinates of the file the determinant-one shear

    (x, y, z, t) ↦ (x, y, z − y, t)

sends the first set onto the second, point for point. The reading counts separate the third set. Thus the three signed-coordinate orbits give exactly two affine classes. All three representatives are centrally symmetric about zero.

### Nineteen points

Each entry counts readings with the column's histogram on **one** representative in that row. Every representative in that row has exactly the same counts.

| Signed-coordinate orbits in the affine class | (1,9,9) | (2,8,9) | (5,7,7) | (5,8,6) | (6,6,7) | (6,7,6) |
|---|---:|---:|---:|---:|---:|---:|
| 1, 2, 4, 5, 7, 8, 9, 14, 15, 16, 19 | 1 | 0 | 0 | 5 | 0 | 2 |
| 3 | 1 | 2 | 0 | 0 | 1 | 0 |
| 6, 24 | 1 | 0 | 0 | 3 | 0 | 1 |
| 10, 11 | 0 | 3 | 0 | 0 | 2 | 0 |
| 12, 13, 18, 20 | 0 | 0 | 0 | 3 | 0 | 4 |
| 17, 21 | 0 | 0 | 2 | 1 | 0 | 2 |
| 22 | 0 | 1 | 0 | 1 | 0 | 2 |
| 23 | 0 | 0 | 0 | 2 | 0 | 2 |

### Why the equivalence check is exhaustive

The sets span four dimensions. Choose five affinely independent sites and append a one to each as a final coordinate. A reading is uniquely determined by its values there. Of the 243 ternary value lists, remove the three constant lists and take one of each remaining opposite pair. For each of the 120 choices solve the five equations by cofactors. The checker verifies the proposed values on the frame and tests every other point using integer numerators and a common denominator.

From the resulting list choose any four readings with independent linear parts. These give an invertible affine map into the ternary four-cube. The determinant test uses each row multiplied by its own nonzero denominator, which preserves independence. The checker identifies the image by looking it up among all signed coordinate permutations of the census representatives. It compares the set of reachable orbits from **each** representative with the set having the same multiset of histograms.

Every affine equivalence to another representative has four such coordinate readings. Permuting and negating those four coordinates only changes the signed-coordinate presentation. This proves exhaustiveness even for real affine equivalences, since the images of the five frame points force the map to have rational coefficients. The histogram criterion is established here only for the two stated sizes.

## Which four-flats can hold this many points?

Write a four-flat in five dimensions as a primitive integer equation with normal vector w and right side b. Any four-flat holding at least 19 ternary unit sites admits such an equation because its sites span the flat. Record the sorted absolute entries of w and the absolute value of b. Coordinate reflections, permutations and reversal of the equation preserve the question.

| Sorted absolute coefficients | Absolute right side | Maximum unit population |
|---|---:|---:|
| 00011, 00111, 01111 | 0 | 20 |
| 01112, 11111, 11112, 11122 | 1 | 19 |
| Every other noncoordinate four-flat | any | at most 18 |

Coordinate four-flats are excluded from this table. Fixing one coordinate to a ternary value leaves a copy of the full four-cube.

For the upper bounds, delete any coordinate with nonzero coefficient. On the flat the resulting projection is injective with affine inverse. Its image is still a unit set since both positive averages and signed affine combinations are preserved. For a noncoordinate flat the omitted coordinate is a nonconstant affine reading on the projected set. We enumerated every such reading. Clearing denominators in its graph equation and removing the common divisor yields exactly the profiles in the table. Conversely the graph of any listed reading over its representative is itself a unit set and realizes the displayed equation up to signed permutations. This proves attainment in the first two rows.

In a ternary five-dimensional unit set of size at least 43, any noncoordinate four-flat holding twenty points must itself be a supporting hyperplane. Its equation has level zero and its sites are centrally symmetric and span the flat. The [full-lattice theorem](FULL.md) puts the entire set in a closed halfspace through zero. Its separating form must vanish on all twenty sites and hence on their whole span.

## Replay

The script needs only Python 3.10 or later and the adjacent JSON file. From this directory run

~~~bash
set -eo pipefail
env -u PYTHONPATH python3 -B profiles.py | diff -u profiles.log -
~~~
