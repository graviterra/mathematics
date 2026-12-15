# 015 · How many labels must agree at once?

**Five labels can suffice where eight were needed.** The difference is what the local checks share. In a three-dimensional distance table, two tetrahedra with disjoint sets of vertices can each request an absolute hand. Testing those requests separately can miss that one calls for the mirror of the placement required by the other.

[Read the study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/atlas/README.md) · [Inspect the Lean statements](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalAtlasResults.lean) · [Download the reproduction archive](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-atlas.zip)

## Three sharp thresholds

Start with finitely many labelled sites required to be distinct and a complete table of squared distances. On each subset, impose the supplied constraints whose labels all appear there. Local coordinates may vary between subsets.

| Shared data and tests | Largest subset needed in the worst case |
|---|---:|
| The complete table and the model’s reflection-invariant tests | 6 |
| The same table plus the requested hands, checked on their own supports | 8 |
| The same table and requests plus a common orientation sign for every ordered quadruple | 5 |

Lean checks both sufficiency and examples defeating smaller bounds. The five-label test asks whether **one choice of signs works everywhere**. Each bit records whether the signed volume of four ordered positions is positive. The distances themselves detect flat cases. The quadruple can serve as a geometric reference even if it has no chemical stereocenter.

Why can extra bookkeeping help? Replacing one vertex of a tetrahedron brings the old and new frames into one five-label test. A succession of such tests can propagate the choice of hand between distant frames. Without that shared choice, a local check can silently reflect its own coordinates.

## Missing distances

If some distances are unknown, all the tests must read one common completion. Filling gaps differently in different subsets defeats the inference. [Family 016](../016/) counts the possible completions when three rows are available.

**Next test.** On the eight-label obstruction, retain only enough intermediate signs to connect the two requested hands. Check which deletions restore the false local agreement.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
