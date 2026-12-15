# 017 · When every neighborhood fits but the ring fails

**On a 72-carbon ring, every one of 72 overlapping windows has a unique match between two frames. Four readings rule out a single match for the molecule.** Each window spans five bonds. The carbon labels are fixed, while the two hydrogens on each carbon may exchange names. Each carbon has to use the same choice wherever it appears.

[Read the study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/path/README.md) · [Inspect the Lean statements](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalPathResults.lean) · [Download the reproduction archive](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-path.zip)

## Four readings expose the conflict

In the two 216-atom coordinate sets, the second structure reverses the height of carbon 5. Each reading below concerns a pair at most three bonds apart.

| Pair of atom labels | Required hydrogen choice |
|---|---|
| 5, 86 | Exchange at carbon 7. |
| 86, 88 | Make the same choice at 7 and 8. |
| 88, 90 | Make the same choice at 8 and 9. |
| 11, 90 | Keep the names at 9. |

Delete any row and the rest agree. The full chain demands opposite choices at its ends. A written argument establishes the minimum number of contradictory readings for this ring family. Lean checks general exchange lemmas and a separate eight-carbon example. The 72 windows are a coordinate replay.

## A general test for local frames

Cover all labels by blocks with local coordinates. Link overlapping blocks so that the blocks carrying each label stay connected through links carrying it. Choose a rigid alignment, possibly reflecting, for each link. Lean proves that the prescribed within-block distances fit one placement exactly when such alignments can be chosen with **identity product around every loop**.

Transport a starting frame along a path of links. The loop condition means different paths give the same answer. Site distinctness and specified hands still need checking on the assembled placement.

**Next test.** Compare the contradictory readings with the [optimal assignment counts](../018/) when small measurement discrepancies are allowed.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
