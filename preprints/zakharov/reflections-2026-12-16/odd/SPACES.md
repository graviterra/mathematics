# The height spaces at equality

Read the [cycle criterion](HEIGHTS.md) and [matching proof](GAUGES.md) first. For a fixed base mask, order its two heights from low to high at every double. We classify the resulting assignments up to adding an affine function of the four base coordinates and simultaneously multiplying the heights by a common nonzero rational. Reflection reverses every double's order. We do not identify individual free parameter choices by the remaining finite site symmetries.

## Representatives

Use the site order in [check_doubles.py](check_doubles.py). The triples come first in lexicographic order, then the axes in coordinate order with the negative sign first. Bit zero denotes the first site. The [exact data](witnesses.json) give a sorted list of heights at every site and a pair (origin, positive step) in every signed link. The latter pairs are immaterial on links whose cycle lengths have gcd greater than one.

| Pattern | Doubles in hex | Singles in hex | Complete surviving choices of local data |
|---|---|---|---:|
| A | 7f0a0aa0a0 | 00b0b00b0b | 1 |
| B | 3f00000000 | c0bfbffdfd | 2 |
| C | 3f00000000 | c09f9fffff | 2 |

On each link requiring a test, record the normalized integer sum for **every** cycle including its choice of label. The [checker](check_space.py) evaluates these integers directly on each representative and its reflection. For a reflection the new chart is $(-a-g,g)$ when the previous chart was $(a,g)$. It checks the endpoint gcd conditions, so each representative really is unit. It also collects every branch that survives the simultaneous elimination, continuing even after a first survivor. Their normalized sums are exactly those of the representative and its reflection. In recovering sums, the local choice with a sole upper loop uses the interval $[-1,0]$ and is translated to $[0,1]$. On these three masks each constrained single-loop link has a non-loop cycle whose sign detects this choice. A sole loop without non-loop cycles would need no such distinction.

## Dimensions and completeness

For a fixed surviving list of sums, let $H$ have one entry per individual label. Use the following linear equations, one for each cycle C in a tested link i.

$$
 \sum_{j\in C} H_j-k(C)a_i-m(C)g_i=0 .
$$

Here $m(C)$ is the recorded sum, and $k(C)$ the length. Put $R$ equal to the rank of this matrix and $B$ equal to the rank on its sixteen chart columns alone. The dimension of the projection of its kernel onto H is $42-R+B$. This follows by subtracting the dimension of the kernel supported on the chart columns. The checker uses integer elimination.

| Pattern | R | B | Projected dimension |
|---|---:|---:|---:|
| A | 44 | 14 | 12 |
| B | 52 | 16 | 6 |
| C | 51 | 16 | 7 |

These are dimensions **before** discarding affine changes and the overall scale. Five independent directions always come from adding affine functions of the base. Each witness supplies a sixth direction by scaling. The remaining directions can be seen explicitly.

* In A the seven half-gaps in the [construction](README.md#a-sharp-example-you-can-vary) are independent. Changing one from one to two changes the corresponding link origin and step from $(-1,2)$ to $(-2,4)$. The check confirms the same normalized sums in all links, for each of the seven changes. Their directions together with the five affine directions have rank twelve. By linearity all positive half-gaps give the same sums. Conversely any assignment with these sums has this form because these twelve directions span. The seven half-gaps must be positive by the ordering of the axis labels.
* In B the affine directions and the representative already have rank six. Its scale must be positive with the label order fixed. Reflection supplies the other branch.
* In C the only additional freedom is the gap at the **positive first axis**, site 33 in zero-based numbering. Keep the midpoint fixed. Decrease the low height by one and increase the high one by one, simultaneously decreasing that link origin by one and increasing its step by two. The normalized sums stay fixed. The resulting direction raises the rank to seven. The scale of the representative is positive by any other double. After normalizing it, the chosen gap can be any positive rational. Its chart step equals this gap, so the same equations and the order continue to hold. Reflection supplies the other branch.

The tests thus prove more than dimension bounds. Each family spans its entire allowed linear space, and the positive parameters give precisely the ordered realizations. The [Lean construction](../lean/TetraStereo/Combinatorics/TernarySeven.lean) independently verifies the positive direction for A after clearing denominators.

## Forgetting the projection

The [affine comparison](compare.py) uses the diagonal entries of the orthogonal projector onto the columns of the matrix with rows $(1,x,y,z,t,H)$. An invertible affine change of coordinates multiplies this matrix on the right by an invertible matrix. A permutation of labels just permutes the diagonal entries. Unequal multisets certify inequivalence. This check compares the three displayed representatives, the 54 earlier templates and the coordinates transcribed from [ZakharovEdel.lean](../lean/TetraStereo/ZakharovEdel.lean). It does not decide every possible equivalence between different parameter choices.


## The three families are disjoint even without a projection

For each direction in five-space count the unordered pairs of labels whose difference lies on it. The number of directions containing exactly sixteen such pairs is preserved by any invertible affine change. It is **zero for A, three for B, and two for C** throughout their allowed parameter ranges. The [calculation](directions.py) uses exact rational arithmetic. [Output](directions.log)

For A the vertical direction contains fifteen chords. For a fixed nonzero projected direction, a pair of sites with the same population contributes at most its population to a horizontal direction. Sites with different populations contribute nothing there since one has height zero and the other has two nonzero heights. For a tilted direction only a pair with at least one double can contribute, and the contribution is at most one. Indeed two matches between two symmetric pairs of heights by a translation force the translation to be zero. Adding these bounds over projected pairs gives at most fifteen horizontal and twelve tilted chords per direction.

For B use the displayed coordinates directly. For C write the variable positive half-gap as X. The vertical count is six. For every other chord divide the signed height difference by the signed number of primitive steps in its projected displacement. The result is a linear function of X. Two chords are parallel exactly when their primitive projected directions and these values agree, orienting the first nonzero projected coordinate positively. Count identical functions in each projected direction. This is the answer except at positive intersections of distinct functions. There are five distinct positive intersection parameters. Direct substitution at each gives the same number of sixteen-chord directions.

This argument separates the whole families. Within a given family it does not give a complete test for affine equivalence.

## Locating the Edel example

The coordinates in [ZakharovEdel.lean](../lean/TetraStereo/ZakharovEdel.lean) transform by

$$
(x,y,z,u,v)\longmapsto(z-u,\ v,\ x,\ -y,\ z+u-v).
$$

The transformation is invertible over the rationals since the first, second and fifth outputs give both the sum and the difference of z and u. The [coordinate replay](compare.py) matches all 42 images with A at half-gaps $(1,1,1,1,2,2,2)$ in axis order. The A representative in the data file has seven equal half-gaps, which explains its different fingerprint.

