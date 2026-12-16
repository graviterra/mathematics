# When a lost first derivative forces an exact collision

**Graviterra Mathematics · 15 December 2026**

If an instrument misses a first-order change, could it still tell the two sides of that change apart at higher precision? For the scalar map *x* ↦ *x*³ the answer at zero is yes. For affine measurements of freely varying unit projectors the answer is **no**.

## Three equivalent tests

A projector records the pairwise products of the components of a unit direction. Allow a finite collection of directions to vary independently on their unit spheres. The observer applies a continuous linear map to the projector entries and adds a constant. At any given pose [Collision.dichotomy](lean/TetraStereo/Combinatorics/LeapCollisionResults.lean#L18) proves equivalence of the following statements.

1. In some neighborhood, no two distinct poses have the same reading.
2. No nonzero tangent vector at the pose is killed by the derivative.
3. In some neighborhood the distance between any two readings is bounded above and below by positive constants times the distance between the poses.

The first statement concerns **all pairs nearby**. The starting pose can be locally isolated among poses with its reading even when other nearby pairs collide.

For example, measure the square of the first coordinate on the unit circle. Near (1, 0) only that point reads 1. For each small positive *s*, the two points with first coordinate √(1 − *s*²) and second coordinate +*s* or −*s* both read 1 − *s*². They approach (1, 0) from different sides. Restricting the second coordinate to be nonnegative removes one member of every such pair. This illustrates why additional constraints matter.

## Keeping the same scale at every site

Let *p* be one unit direction and *v* a perpendicular velocity. The construction uses a pair of directions *ap* ± *bv*. Choose the two coefficients so that both directions have unit length and *ab* = *t*. For small *t* the branch near (1, 0) exists even if *v* vanishes.

Subtract the two projectors. Their diagonal-in-sign terms cancel and the difference is exactly twice *t* times the derivative of the projector along *v*. The velocity can have a different length at every site. The product *ab* is the same at every site. This is what keeps a cancellation across sites exact, even for a measurement mixing many rings.

[The curve](lean/TetraStereo/Combinatorics/LeapCollisionCurve.lean) therefore gives two nearby configurations with identical output whenever the combined derivative misses a nonzero tangent vector. In the opposite direction, [the local estimate](lean/TetraStereo/Combinatorics/LeapCollisionLocal.lean) adds squared lengths to the observation so the derivative also controls radial changes. Those extra differences vanish between admissible unit poses.

## What can be lost on a triene chain?

[Triene.lost_information](lean/TetraStereo/Combinatorics/LeapCollisionResults.lean#L52) applies the construction to an affine report formed from the actual normalized readings. The two raw tables differ. Their projectors differ. Their processed reports agree. Any strict carrier inequalities already satisfied at the starting point can be maintained.

The common report may change with *t*. Open sign tests allow both branches to remain admissible near the starting pose. Extra exact equations, such as circuit constraints between rings, may remove those branches. The result makes no claim for arbitrary closed constrained subsets.

## Verification and citation

The 6 new Lean modules contain 24 explicit kernel-authority checks. A separate Lean kernel replay matched all 105 project modules in the dependency closure. An independent agent reviewed the claims and their hypotheses. External expert review and historical priority remain open.

[How to reproduce](REPLAY.md) · [Replay log](evidence/kernel-replay.log) · [Archive contents](SHA256SUMS)

Suggested citation — Graviterra. *When a lost first derivative forces an exact collision*. Graviterra Mathematics, 15 December 2026. Include the repository revision and theorem name. The original exposition is licensed under CC BY 4.0 and the Lean sources under [Apache 2.0](lean/LICENSE). Third-party dependencies retain their own terms.
