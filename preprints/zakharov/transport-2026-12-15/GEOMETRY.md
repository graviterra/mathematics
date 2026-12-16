# Forty-two points beyond the ternary cube

[Main study](README.md) · [Projection bound](lean/TetraStereo/Combinatorics/ShortParityCube.lean#L55) · [Construction](lean/TetraStereo/Combinatorics/ShortParityCubeUnit.lean#L98) · [Failure of affine embedding](lean/TetraStereo/Combinatorics/ShortParityCubeTernary.lean#L38)

Allow the first two coordinates of each point to be arbitrary integers. Require the last three coordinates to lie at one of the eight corners or six face centres of the cube [−1,1]³. Equivalently, these triples have entries in {−1,0,1} and odd coordinate sum. Several points may project to one site.

A configuration must pass the intrinsic lattice test. On a support of at least two different labels, a positive rational average must never equal an integral affine combination of the same labels. The integer coefficients may be negative and must sum to one.

**The exact maximum under this projection condition is 42. Every maximizer has three points over each of the fourteen sites.** The restriction to the fourteen sites is essential to this proof.

## Counting by tetrahedra

Each site carries at most four points by the two-dimensional bound. Take any two cube corners at the ends of a face diagonal, together with their midpoint. These three sites lift into three dimensions, so their combined population is at most nine. At nine, the sum of the integral line coordinates −1, 0, 1 over the nine points must be divisible by three. If the two corner populations differ modulo three, the bound therefore drops to eight. [Line lemma](lean/TetraStereo/Combinatorics/ShortParityCubeLines.lean)

Split the corners into two tetrahedra according to the product of their coordinate signs. Each tetrahedron has the same six edge midpoints. On one triangular face let *s* be the total population of its corners and *D* the total at its three edge midpoints.

> **4*s* + 3*D* ≤ 63**, with equality only if *s* = 9.

For *s* ≤ 6, use *D* ≤ 12. For *s* ≥ 9, sum the three line bounds to get 2*s* + *D* ≤ 27. For *s* = 7 or 8, the three corner populations cannot all agree modulo three. At least two of the edges lose a unit, giving 2*s* + *D* ≤ 25.

Summing over a tetrahedron and dividing by six bounds twice its corner population plus the six midpoint populations by 42. Summing the two tetrahedron bounds counts every point twice. Equality forces every triangular corner sum to be nine. Hence each corner has three points, and the line and total bounds force all six midpoint populations to be three as well. [Counting proof](lean/TetraStereo/Combinatorics/ShortParityCubeCounts.lean)

## Coordinates of a maximizer

Let *u* = (1,0), *v* = (0,1), *D* = *u* + *v* and *T* = {0, *u*, *v*}. In the table each set operation acts pointwise on the three elements of *T*. The last three coordinates name a site, and the table gives all three options for the first two coordinates. The vectors *e*₁, *e*₂ and *e*₃ are the three coordinate unit vectors in the projection.

| Site | First two coordinates |
|---|---|
| Any of the eight corners | 2*T* |
| +*e*₁ or +*e*₂ | 2*T* − *D* |
| −*e*₁ | 2*T* + 3*u* − *D* |
| −*e*₂ | 2*T* + 3*v* − *D* |
| Either sign of *e*₃ | 2*D* − 4*T* |

[Exact coordinate array](lean/TetraStereo/Combinatorics/ShortParityCubePoints.lean) · [Face lemmas](lean/TetraStereo/Combinatorics/ShortParityCubeFaces.lean) · [Attainment](lean/TetraStereo/Combinatorics/ShortParityCubeUnit.lean#L119)

The odd sum of the last three coordinates forces any hypothetical offending average onto a square face. The shifted and doubled triangles on that face satisfy different congruences. The face lemmas force the projected site to be fixed. At a fixed site each of the first two coordinates takes only two values, so both must also be fixed. This contradicts the use of different labels.

## Why no affine ternary encoding exists

Suppose a rational affine function takes only values −1, 0, 1 on these points. Write α and β for the coefficients of the first two coordinates. Pure differences of 4*u* and 4*v* above +*e*₃ show that both absolute values are at most one half. At the corners, 2α and 2β are integers, and twice each of the three projected slopes is integral too.

Compare the opposite *e*₁ sites at matching triangle indices. The difference in the first two coordinates is 3*u*, and the projected contribution is integral. Thus 3α is integral. The *e*₂ sites likewise give integral 3β. Both coefficients must be integers and consequently vanish.

Every [ternary affine reading](lean/TetraStereo/Combinatorics/ShortParityCubeTernary.lean#L19) therefore collapses all three points at each site. Adding more such readings never separates them. This shows exactly what an exhaustive search in affine ternary models could miss. It does not exclude a 43-point configuration of a different shape.
