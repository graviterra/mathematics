# 019 · A distance forced by three dimensions

**Twelve squared distances on six sites force another square to be 2 in three dimensions. In four dimensions it can take every value above 0 through 4, even if all sites must be distinct.**

[Read the study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/choice/README.md) · [Inspect the Lean statements](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalChoiceResults.lean) · [Download the reproduction archive](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-choice.zip)

## Try the construction

Place O at the origin. Put Z, A, B, C and D one unit from O. Set the squared distances ZA, ZB, ZC, ZD, AB, BC and AD to 2. What is CD²?

The first three vectors Z, A and B are orthonormal. C is perpendicular to Z and B, and D is perpendicular to Z and A. In three dimensions that puts C on the A axis and D on the B axis. Their squared separation must be 2.

In four dimensions put C on the fourth axis. Move D along the unit semicircle from C to −C through −B. Omitting the start keeps all six sites distinct and removes only the value zero. The antipodal endpoint still gives 4.

## How reliable is the missing square?

Allow every measured square an error of at most ε. In three dimensions a uniform guarantee of at most *K*ε error in CD² holds for sufficiently small positive ε **exactly when *K* exceeds 11**. Lean verifies that every positive window contains a failure at 11. The infimum alone would give the wrong guarantee.

The study also gives exact algebraic witnesses for feasible finite polynomial inputs and counts labelled shapes for the specified geometric model. A component with a changing pair distance contributes a continuum of shapes. The independent Python replay checked 27 positive witnesses and repeated 17 negative decisions with the same solver. Those negative runs lack independent refutation certificates.

The six-site edges represent readings with no implied valence or bond order.

**Next test.** Apply the same error analysis after adding one of the missing readings AC or BD.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
