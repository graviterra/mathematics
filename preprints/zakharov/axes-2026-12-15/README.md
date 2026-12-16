# Eleven sizes remain in the prime comparison

**For every prime above 2<sup>1,048,576</sup>, the five-dimensional maxima differ by at most six.** If either reaches 54, they agree. In dimensions zero through four we get equality outright.

[Lean proof of the numerical bounds](lean/TetraStereo/Combinatorics/ShortLastGap.lean) · [Verification](REPLAY.md) · [Complete replay archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/axes-2026-12-15/reproduction.zip)

## What we can decide

In a vector space over the field with *p* elements, choose *p* vectors from a set, allowing repetitions. Require every choice that sums to zero to repeat a single vector. Write *w*(*p*, *d*) for the largest possible size of the set in dimension *d*. The corresponding geometric maximum *L*(*d*) counts vertices of hollow rational polytopes in dimension at most *d*, using the lattice intrinsic to each face.

For a given size *m*, ask whether each problem admits at least *m* points. The table applies to every prime above the displayed cutoff.

| Question | Kernel-checked conclusion |
|---|---|
| Do the two maxima agree in dimension at most four? | [Yes, in each dimension](lean/TetraStereo/Combinatorics/ShortLastFour.lean#L23). In dimension three [both are nine](lean/TetraStereo/Combinatorics/ShortLastThree.lean#L37). |
| In dimension five, do the size tests agree at *m*? | [Yes for *m* ≤ 42 and for *m* ≥ 54](lean/TetraStereo/Combinatorics/ShortLastGap.lean#L83). |
| How far apart can the two five-dimensional answers be? | [At most six](lean/TetraStereo/Combinatorics/ShortLastGap.lean#L62). A discrepancy forces the larger maximum to lie between 43 and 53. |
| What would guarantee equality in dimension five? | [Either maximum reaching 54, or *L*(4) reaching 27](lean/TetraStereo/Combinatorics/ShortLastGap.lean#L74), suffices. |

For example, if the finite-field answer at such a prime were 42, the geometric answer would be between 42 and 48. If it were 60, the geometric answer would be exactly 60. These examples illustrate the theorem. We have not evaluated either case.

**The distinction between a size test and an upper bound matters.** A maximum greater than 53 is compatible with the result. The [qualitative proof](https://github.com/graviterra/mathematics/tree/6c64d0fce0300a42effd6cc60604ab2708399fa7/preprints/zakharov/2026-12-15) already implies equality at all sufficiently large primes. The exact value of *L*(5) and a numerical threshold guaranteeing equality in every case in dimension five remain open here.

## Why only eleven sizes?

**One free coordinate can be replaced.** For dimensions one through five and between 2 and 126 labels, a valid configuration admits a finite tree of affine tests on subsets of its labels. Suppose that in dimension *d* we can prescribe *d* − 1 bounded affine coordinates independent modulo constants. Complete them with one coordinate. Determinants using the last coordinate depend linearly on its entries. The other determinants are constant. The [cofactor estimate](lean/TetraStereo/Combinatorics/ShortLastMinor.lean#L28) limits the tests to sums of at most seven entries with integer coefficients of magnitude at most 2<sup>7,170</sup>.

The [rational construction](lean/TetraStereo/Combinatorics/SmallLinearSparse.lean#L120) and the [prime-field construction](lean/TetraStereo/Combinatorics/SmallLinearLift.lean#L75) preserve which of those sums vanish. The new integer coordinate has magnitude at most 2<sup>1,005,280</sup>. Each prescribed coordinate contributes a factor at most 2<sup>894</sup> to the determinant estimate. With at most four such coordinates and ten bits for the factorial, the total exponent is at most 1,008,866. The [transfer proof](lean/TetraStereo/Combinatorics/ShortLastTransfer.lean) uses the common cutoff above. It preserves enough tests to realize the same size, even if the coordinates of a witness change.

**Dimension four forces enough bounded directions.** A [slice of Edel’s construction](lean/TetraStereo/Combinatorics/SmallTwenty.lean) supplies twenty labels. With at most two nonconstant directions in a terminal test, the planar count permits at most nineteen in dimension four. Thus a maximizer has the three directions needed for the replacement. This gives both a [bounded integral model](lean/TetraStereo/Combinatorics/ShortLastFourLower.lean#L8) and the reverse inequality over [one prime](lean/TetraStereo/Combinatorics/ShortLastFour.lean).

**A discrepancy in dimension five forces rank two or three.** Doubling a four-dimensional configuration and using Edel’s full example put both maxima at or above the larger of 42 and 2*L*(4). A single direction only supports two layers. Four directions allow the replacement above. For a witness larger than the other maximum, [every bounded terminal root](lean/TetraStereo/Combinatorics/ShortLastWindow.lean) has rank two or three modulo constants.

**Counting on flats works at a fixed prime.** Subtract one point from every point on the chosen support. Reduction can only lower the rank of the resulting integer matrix. We can therefore [compress the restricted rows](lean/TetraStereo/Combinatorics/ShortLastCenter.lean) without dividing by the denominators of a rational parametrization. This turns the lower-dimensional maxima into [bounds on the number of labels](lean/TetraStereo/Combinatorics/ShortLastFlat.lean) on points, lines and planes of the projected configuration.

Write *n* for the larger maximum in a discrepancy. Planar images give 2*n* ≤ 3*L*(4) + 27. The [spatial covers](lean/TetraStereo/Combinatorics/SmallSpatialCovers.lean) give 3*n* ≤ 62 + 4*L*(4), which also follows from the planar bound in this range. If *s* is the smaller maximum, then *s* ≥ 42 and *s* ≥ 2*L*(4). Consequently 3(*n* − *s*) ≤ 62 − *s* ≤ 20, proving the gap of six.

**Parity cuts off the last case at 53.** The only remaining chart above 51 is the third dilate of the standard tetrahedron. Eighteen lines each hold at most nine labels. Each site lies on three lines. Nine of the lines can be chosen so that each site lies on an even number of those nine. Their combined count is even, hence at most 80. The other nine contribute at most 81. Thus [3*n* ≤ 161](lean/TetraStereo/Combinatorics/SmallSpatialSharp.lean#L47).

## What remains to test

[Equality in dimension five](lean/TetraStereo/Combinatorics/ShortLastFive.lean#L32) holds exactly when the prime-field ideal test agrees with the condition *B*(*m*) = 0 at every size from 43 through 53. The [earlier construction](https://github.com/graviterra/mathematics/tree/e5278cd567ad6f15d209144988f5c4e8eb2d02b3/preprints/zakharov/ideal-tests-2026-12-15) explains the integers and the use of qualitative stabilization for that part of the argument.

Multiplying the nonzero *B*(*m*) in this interval gives a positive integer independent of both unknown maxima. [Every upward jump requires a prime divisor of this product](lean/TetraStereo/Combinatorics/ShortLastFive.lean#L59). This gives a necessary condition. The prime-field test determines whether a candidate prime actually causes an upward jump. Downward jumps require a separate check. The product has not been evaluated. The separate [size comparison proof](lean/TetraStereo/Combinatorics/ShortLastGap.lean) uses neither these integers nor qualitative stabilization in dimension five.
