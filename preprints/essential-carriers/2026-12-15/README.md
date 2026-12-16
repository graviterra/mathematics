# A single carrier can be essential at arbitrarily many ring sites

**Graviterra Mathematics · 15 December 2026**

**One direction can matter at each of a hundred rings.** Consider 101 six-membered rings in a fixed pose. The problem is to find one oriented unit normal acceptable to all the sites. There is a rational pose in which the full test fails, but each of 100 different single omissions makes it feasible. The same statement holds for arbitrarily long chains.

An omission removes one scalar comparison on a carrier direction. All atoms, bonds, coordinates and carrier orders stay in place. A different common normal may witness each deletion.

## Two claims on the same chain

For every integer *N* ≥ 3, [LeapGerm.embedded](lean/TetraStereo/Combinatorics/LeapGermEmbedded.lean#L44) supplies a connected chain of *N* + 1 rings. Each ring has one ordered Z site with a bond axis and four signed carrier rays. The squared axial tolerance is 121/225, inclusive. Each signed carrier projection must be positive and its square must exceed 4/9 after normalization.

1. **The full system fails.** On each of the *N* grid rings there is one specified carrier comparison whose omission admits a common normal passing every other test, including every axial test. The omitted comparison fails at that witness.
2. **A selected subsystem is minimal.** One side of the anchor axial bound, one of its four identical carrier comparisons and the *N* designated grid comparisons give *N* + 2 scalar tests. These alone are infeasible. Every proper subset is feasible on the unit sphere. Removing the merged anchor comparison from this smaller subsystem is different from dropping a single duplicate in the full system.

## How the geometry works

Multiply the unknown unit normal by 15 to obtain a point (*x*, *y*, *z*) on a sphere of radius 15. The two anchor comparisons require *x* > 10 and *z* ≤ 11. The tilted comparisons force *z* positive. Thus the horizontal component has length at least √104.

The [arc construction](lean/TetraStereo/Combinatorics/LeapGermArc.lean) places a grid between (10, −2) and (10, 2) on the circle of squared radius 104. [One rational tilt](lean/TetraStereo/Combinatorics/LeapGermGrid.lean) makes the excluded regions cover the required arc while leaving each comparison a point it alone excludes. The proof gives a witness at height 11 when any one of the tilted comparisons is omitted. [Two additional witnesses](lean/TetraStereo/Combinatorics/LeapGermScalar.lean) handle the two anchor rows of the smaller subsystem.

## From inequalities to atoms

[Eight rational sites per block](lean/TetraStereo/Combinatorics/LeapGermPose.lean) realize the ring and its two pendants. [Signed cross products](lean/TetraStereo/Combinatorics/LeapGermRays.lean) recover the intended rays. The [actual pose tests](lean/TetraStereo/Combinatorics/LeapGermRealize.lean) retain all other constraints after each omission.

The [bond graph](lean/TetraStereo/Combinatorics/LeapGermGraph.lean) links consecutive blocks by unit vertical segments. Within a block, [projection to one planar drawing](lean/TetraStereo/Combinatorics/LeapGermPlane.lean) separates nonincident edges. [Height bounds](lean/TetraStereo/Combinatorics/LeapGermLayers.lean) and a [connector argument](lean/TetraStereo/Combinatorics/LeapGermDrawing.lean) rule out crossings between blocks. Lean proves the atom positions are distinct and that any two intersecting segments share an endpoint.

This is a geometric obstruction with prescribed carrier order. It supplies no lower bound on clearance, conformational energy calculation or claim about chemical stability.

## Verification and citation

The 14 new Lean modules contain 45 explicit kernel-authority checks. A separate Lean kernel replay matched all 58 project modules in the dependency closure. An independent agent reviewed the claims and their hypotheses. External expert review and historical priority remain open.

[How to reproduce](REPLAY.md) · [Replay log](evidence/kernel-replay.log) · [Archive contents](SHA256SUMS)

Suggested citation — Graviterra. *A single carrier can be essential at arbitrarily many ring sites*. Graviterra Mathematics, 15 December 2026. Include the repository revision and theorem name. The original exposition is licensed under CC BY 4.0 and the Lean sources under [Apache 2.0](lean/LICENSE). Third-party dependencies retain their own terms.
