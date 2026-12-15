# 013 · How far can every site move from one atom?

**Pick a vertex on a closed chain. Every other vertex can simultaneously reach its greatest possible distance from that vertex.** The construction works for any feasible ring of at least three vertices, with positive side lengths in finite closed intervals and lower bounds on distances from the chosen vertex. Coincidences, straight runs and retraced edges are allowed.

[Read the study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/flip/README.md) · [Inspect the Lean statements](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalFlipResults.lean) · [Download the reproduction archive](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-flip.zip)

## The two routes around the ring

For each side, its minimum length must be at most the sum of the other sides’ maximum lengths. For each required separation, total the maximum side lengths along each of the two routes from the chosen vertex. Neither total may fall below the requirement.

These easy tests are also sufficient. The Lean proof constructs one planar pose attaining the shorter of those two route bounds at every vertex. It also proves that **any two feasible poses can be joined in three dimensions** while preserving the bounds. Extra conditions such as avoiding crossings need their own argument.

## Change the origin of one reading

Divide a ring into four chains of equal total length *L*, with corners A, B, C, D. Now require AC to be at least *u* and BD at least *v*. For nonnegative bounds the exact condition is

$$
u^2 + v^2 \le 4L^2.
$$

Both diagonals can separately reach 1.5*L*. Asking for both at once costs 4.5*L*² on the left. A quadrilateral identity excludes that possibility. A rhombus realizes every feasible pair of lower bounds, even after subdividing its sides.

The second example concerns existence. It gives no general connectivity rule for rings with two contact centers. [Family 014](../014/) shows how a remote separation can block a path between valid endpoints.

**Next test.** Impose distinct sites on the extremal planar construction. Determine which route bounds remain attainable and which can only be approached.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
