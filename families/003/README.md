# 003 · Straight-edge motion of spatial graphs

**Can a cage have a hand even when every ring is unknotted?** Join every pair of five vertices. Replace one edge by two segments through a sixth vertex. The [coordinate example](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/papers/six-vertex-cage-colours.md) places all six sites on the curve (t, t², t³) at the integers 0 through 5.

Every cycle is unknotted. No two cycles are disjoint. Yet a signed crossing sum for the entire subdivided graph, the Simon invariant, is +1 on this drawing and −1 on its mirror. Keeping site identities fixed, no motion can carry one to the other without a collision.

## What decides every six-site case?

Fix a simple graph on six labelled vertices in three-dimensional space. Keep edges straight and allow their lengths and angles to vary. Throughout the motion, vertices stay distinct, every vertex avoids nonincident edges and edges meet only at shared endpoints. The [classification](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/papers/six-vertex-subgraphs.md) gives two necessary and sufficient tests.

1. **Match spatial-graph homology.** Compare signed linking numbers of disjoint cycles and the Simon invariants of subdivisions of K₅ and K₃,₃. These measurements come from [Shinjo and Taniyama](https://doi.org/10.1016/S0166-8641%2803%2900101-9).
2. **Match each six-cycle as an ordered hexagon.** Use the same starting site and direction at both ends. [Calvo’s classification](https://arxiv.org/pdf/math/9904037#page=11) gives one unknotted type and distinguishes trefoils by hand and geometric curl.

If equally labelled sites may exchange, apply one graph symmetry to all readings together. For the example above, none of 24 inequivalent patterns using a palette of two labels distinguishes the mirrors. With three labels, [9 of 180 do](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/check_six_vertex_cage_colours.py).

## Evidence and boundary

The written proof combines the earlier invariants with an [exact comparison](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/check_six_vertex_subgraph_invariants.py) of 156 graph types against 3,120 general-position point orders. Across 486,720 cases, the readings distinguish every component of each labelled graph. Keeping the direct K₅ reading but omitting the Simon readings on K₃,₃ and subdivided K₅ produces collisions on eight graph types. The [replay archive](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/papers/data/reproduction/six-vertex-ring-motion.zip) includes a separate Lean calculation for a marked example. The full classification relies on the written argument and finite computation.

No local hand or angle constraints are imposed. A [seven-edge example](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/papers/heptagon-motion.md) shows why the test cannot simply extend to longer rings.

**Next test.** Independently reconstruct the [9,000 boundaries](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/novelty/reviews/T.md#t02) between point orders. Verify that every permitted crossing has a continuous witness and that no other crossing connects two components.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
