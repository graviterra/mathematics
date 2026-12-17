# The four-dimensional ternary maximum is exactly 20

**Theorem.** Every unit configuration contained in {−1,0,1}⁴ has at most 20 points. Equality is attained by the [cube with six signed pairs](../lean/TetraStereo/Combinatorics/TernaryCube.lean) at unit half-gaps. This is an exact answer for the entire ternary grid. Arbitrary rational four-space is a wider problem.

The proof strengthens the auxiliary 21 bound used in the [centered theorem](README.md). That earlier bound can be read independently. The proof below uses the character reduction and moment bound from Sections 1 and 3, and the reduction to twelve normals in [the halfspace argument](HALF.md). It is independent of the five-dimensional classification results.

## Missing center

Assume 21 labels. They must affinely span by the three-dimensional cap. For a missing lattice center take a minimizing change of coordinates and character as in [Section 1](README.md#1-from-a-missed-center-to-a-character).

* For odd p, one, two or three affected coordinates give respectively at most 9, 3·4 or 9·2 points. Four affected coordinates give at most 19 by the fourth moment when p≥5. At p=3 the sites split into ten of sum −2, sixteen of sum 1 and one of sum 4. In the first layer three points on an edge are impossible, so counting over the six edges gives 3F+D ≤12, with D ≤6, in the notation of Section 5. Hence F+D ≤8. In the second layer at each eᵢ we have cᵢ+3bᵢ ≤6 by the line cap. In fact cᵢ+2bᵢ ≤5. Otherwise bᵢ=0 and all six sites are occupied. After subtracting eᵢ they are the directed roots in the remaining three coordinates. A directed triangle and an opposite pair both sum to zero. Concatenating gives a positive average, and subtracting the pair from the triangle gives the same point with signed mass one. Thus the second layer holds at most ten points. The total is at most 19.
* For q a power of two greater than two all four coefficients are odd. At q=4 normalization gives sum ±2 and only twenty possible sites. At q≥8 use the [modulo-eight calculation](cosets.log) with one unused coordinate appended. A 21-point set would imply at least 63 sites after allowing that free ternary coordinate. No such profile occurs.
* At q=2 a single affected coordinate gives at most 18 and two give at most 16. With three affected coordinates project onto them. The possible sites are the eight cube corners and the six signed axes. Let C and A be their total occupancies respectively. Each site carries at most two labels, so A ≤12. Each of the twelve face diagonals lifts to a plane with capacity four. Each corner belongs to three diagonals and each axis site to two. Hence 3C+2A ≤48 and 3(C+A) ≤60.
* With all four coefficients odd there are forty sites of odd coordinate sum. Use the same three-slice enumeration as below, requiring odd sum in place of the halfspace constraint. No normal or symmetry reduction is needed. All 46,414,188 layer triples fail a coordinate-slice check. [Replay](twenty.log)
* There is also a separate argument for the last two parity cases. Multiply the configuration by {−1,1} as in Section 2. At 42 points the [three-coordinate theorem](../plane/CLASSIFICATION.md) requires exactly three labels above each projected site. Our fibers have even size, so this cannot occur. The [four-coordinate theorem](../odd/README.md) requires six or fifteen doubled sites. Our 21 fibers are all double, again impossible.

## Closed halfspaces

If the origin belongs to the signed affine lattice, the set lies in a closed halfspace through zero. As in the [flat cover proof](HALF.md), a signed permutation puts the normal among twelve possibilities. For 0011 the fourfold cover of cost 81 already gives at most twenty. For the other eleven take the last coordinate of the sorted normal as the slicing coordinate. The [replay](twenty.py) puts this coordinate first in its bit representation.

Let a,b,c count the negative, zero and positive slices, respectively. Each slice lies in a three-flat so each count lies between three and nine. Enumerate all triples of counts summing to 21, subject to the following two reductions.

* For normal 0111 we can choose a ≤4. The sum of the last three coordinates is nonnegative, with at most nine points at each of levels zero and one. The total of this sum is therefore at least 15. The three positive slice counts total at most 27, leaving at most twelve negative incidences. Choose a nonzero coordinate of the normal with at most four negative incidences and permute it into the slicing position.
* For normal 1111 the same argument leaves at most 36−15=21 negative incidences across four coordinates. Choose a ≤5. If the minimum is five, at least three coordinates have negative count five. There are at least 20+15=35 positive incidences, so at least three coordinates have positive count nine. Choose a coordinate in both groups, giving a=5 and c=9.

Use the [slice sieve](diagonal.py) described in [Section 6](README.md#6-the-four-dimensional-halfspaces) on each candidate slice. Fixing another coordinate at one value picks a nine-bit mask on each of the three slices. Joining the three masks in order gives the complete 27-bit mask for a different three-flat. Test this for all nine other coordinate slices. The [recorded run](twenty.log) covers 980,681,142 layer triples. Only four pass, all at normal 1122. In each, ten points share one value of the sum of all four coordinates, contradicting the three-dimensional cap. Thus 21 is impossible.

This upper bound combines written arguments and finite tests. The computer portion uses integer operations. The arrays store point membership and sets of primitive lengths. No optimizer, floating-point threshold or cached input is used. To reproduce the closed-halfspace test from this directory with NumPy, run

~~~bash
set -eo pipefail
python3 -B half.py | diff - half.log
python3 -B twenty.py | diff - twenty.log
~~~
