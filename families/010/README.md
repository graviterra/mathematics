# 010 · Geometric constraints invisible to local measurements

**How many turns must we inspect together to catch a collision?** Draw a ladder with seven rungs. Put a carbon at each end of every rung and another at its midpoint in the drawing. The resulting graph has 21 sites and six adjacent six-membered rings. Each rung is a two-bond path that bends in space.

[Read the illustrated proof](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/cages-note.pdf) · [Download the examples](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/ring-theorems.zip)

## Five choices force a collision

Use straight unit bonds and exact tetrahedral angles in three dimensions. Vertices must be distinct and edges may meet only at shared ends. On one rail, take the sign of the determinant of three outgoing bond vectors at each of the five internal sites. Order the vectors toward the previous rail site, the next rail site and the rung centre.

The pattern **− + + + −** forces the middle sites of rungs 1 and 5 to coincide, numbering from zero. Remove any one sign and the graph fits. The largest achievable minimum distance between distinct sites after each omission, in order, is **1/9, 1, 1, 1, 1/9** in bond units. The two end repairs therefore need very close contacts. This example assumes no extra clearance.

## A sharp boundary on longer strips

Let every nonbonded carbon pair, including sites two bonds apart, stay at least *r* bond lengths apart. For strips with *L* ≥ 5 edges per rail the answer changes abruptly.

| Inclusive minimum distance | Which tests suffice? |
|---|---|
| 0 ≤ *r* ≤ 1 | For every *k*, some strip has an impossible pattern whose every restriction to at most *k* signs extends on that same strip. |
| 1 < *r* ≤ √(8/3) | Pair tests suffice. The interior signs alternate and the two end signs are free, giving exactly eight sign patterns. |
| *r* > √(8/3) | No embedding exists. |

The tests use only the recorded signs. They may inspect widely separated sites. Algorithms that retain additional geometric information lie outside this bound.

## Counting the repairs

Up to translations and proper rotations, the labelled strip has **88** embeddings before the five choices are imposed. Free just one choice and the counts are **2, 4, 4, 4, 2** in order. See the [expanded study](../../preprints/cages/2026-12-15/) and [exact orbit theorem](../../formalizations/lean/TetraStereo/Combinatorics/HexagonOrbit.lean#L98-L110).

## Evidence and next test

[Lean endpoints](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/HexagonResults.lean) include the collision, five releases and [clearance classification](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/HexagonClearance.lean#L56-L99). The [integer replay](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/check_hexagon_turns.py) tests particular lengths. [Gottlob’s Proposition 4.2](https://www.cs.ox.ac.uk/files/4802/GottlobMinimalAIJ.pdf#page=14) gives the general logic of recovering a relation from its projections. The geometric question is which relations these strips of ideal bonds can realize. These signs depend on a chosen order of bonds. The result implies no chemical stability or CIP assignment.

The [tolerance estimate](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/novelty/reviews/W.md#w04) shrinks as strips grow. Can one positive error allowance on squared lengths and bond dot products preserve the unbounded obstruction at clearance 4/5 for every *k*?

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
