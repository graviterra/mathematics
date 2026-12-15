# 016 · Three anchors and the distances still missing

**With three complete distance rows, you can count exactly how many further measurements would settle the whole table.** Fix three noncollinear anchors and suppose the readings admit at least one placement of all the labelled sites at distinct positions in three dimensions. Other constraints on the competing placements would change the count.

[Read the study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/plane/README.md) · [Inspect the Lean statements](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalPlaneResults.lean) · [Download the reproduction archive](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-plane.zip)

## A graph of unresolved choices

Distances to the three anchors specify a site’s projection onto their plane and its absolute height. A nonzero height leaves a choice of side. Two distinct labels with the same projection and absolute height must occupy opposite sides, so they share one choice.

Make a vertex for each such off-plane profile, retaining isolated vertices. Connect two profiles when an additional measured pair joins them. That distance fixes whether the two sites are on the same side or opposite sides. Flipping an entire component preserves all the readings.

With *c* connected components the study gives these counts. Lean checks the version with rational anchor readings.

| Quantity | Value |
|---|---:|
| Labelled placements up to translation and proper rotation | 2<sup>c</sup> |
| Complete squared-distance tables | 2<sup>max(c − 1, 0)</sup> |
| Further pair readings needed to determine the table | max(*c* − 1, 0) |

For three components this gives eight placements, four tables and two more readings. Choose one site per component and measure from the first to each of the others. Each reading can join at most two components. Even choosing the next pair after seeing earlier answers cannot improve the bound.

## Where the count stops

Measuring each site from any three neighbors need not give three common anchor rows. A site with three carefully chosen neighbors can impose a relation on three signs that no system of pairwise parity equations can express.

**Next test.** Remove one anchor reading from a small table. Use [the general solver](../011/) to test whether all remaining ambiguities can still be described by component flips.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
