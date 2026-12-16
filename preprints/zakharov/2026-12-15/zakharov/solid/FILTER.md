# Reducing the lift tables from twelve models

[GeoActualFinal](../../lean/TetraStereo/Combinatorics/GeoActualFinal.lean) proves `Zakharov.Family.Shadow.final_filter`. It preserves the same mass, model, labels and affine projection in the lifted table. Only the model list narrows. The Lean identifiers start at zero. Here the numbers start at one.

| Lift mass | After rational covers | After moment and parity tests |
|---|---|---|
| 19 | 2, 3, 8, 9, 10, 11, 12 | 3, 8, 10, 11, 12 |
| 20 | 3, 8, 10 | 8, 10 |

The theorem is an exclusion. It does not imply that every remaining model can realize such a lift. The [seven projection proofs](../CLOSURE.md#seven-projection-checks) establish that the resulting tables are among the 2,604 rows.

## Why the filter is valid

[GeoActualFilter](../../lean/TetraStereo/Combinatorics/GeoActualFilter.lean) applies rational covers. For each model take a collection of points, lines and planes with integer multiplicities. Each point in the model is covered at least `k` times, where `k` is the scale in the certificate. Every label in the lift lies at such a point, so the total incidence count is at least `km` for `m` labels. By [the cut rules](../../lean/TetraStereo/Combinatorics/GeoActualSite.lean), points cost two, lines four and planes nine. The sum of those costs with multiplicities bounds the incidence count from above.

| Model | Scale | Cost | Bound on mass |
|---:|---:|---:|---:|
| 1 | 1 | 16 | 16 |
| 2 | 3 | 58 | 58/3 |
| 3 | 1 | 20 | 20 |
| 4 | 4 | 75 | 75/4 |
| 5 | 1 | 16 | 16 |
| 6 | 1 | 18 | 18 |
| 7 | 1 | 16 | 16 |
| 8 | 6 | 128 | 64/3 |
| 9 | 1 | 19 | 19 |
| 10 | 2 | 40 | 20 |
| 11 | 1 | 19 | 19 |
| 12 | 1 | 19 | 19 |

[The generator](actual_filter.py) reuses the rational parametrizations from [covers.py](covers.py), site coordinates from [ten.json](ten.json) and eleven covers from [dual.json](dual.json). For model 4 the existing cover costs 19, so a sharper certificate is needed. The dedicated fourfold cover in `FOUR` uses four points with multiplicity three, six lines with multiplicity one and one plane with multiplicity three. Its cost is `4 × 3 × 2 + 6 × 4 + 3 × 9 = 75`. This certificate comes from the rational covering linear program using the point, collinearity and coplanarity constraints in the study's `lifts.conditions`. It is independent of the sixfold pruning weights used inside that search.

Lean checks all ticket dimensions and denominators, site incidences, weighted costs and both threshold decisions by kernel reduction. The argument only requires upper bounds. It does not rely on the solver's optimality.

## Two nine-label planes exclude models 2 and 9

[GeoActualFilterReduced](../../lean/TetraStereo/Combinatorics/GeoActualFilterReduced.lean) applies the coordinate congruence at mass 19. The [occupancy identities](../../lean/TetraStereo/Combinatorics/GeoActualFilterCount.lean) let Lean verify each proposed equality on every site, then sum it over the actual labels. [GeoActualFilterArithmetic](../../lean/TetraStereo/Combinatorics/GeoActualFilterArithmetic.lean) contains the contradictions.

- In model 2 the plane `−x + 2y − z = −2` contains nine labels. The point and line bounds leave ten slots across its eight sites, so exactly one slot is unused. With every slot filled, the sums of x and y would be 20 and 5. To make both sums divisible by three the missing slot would need x and y both congruent to two modulo three. No such slot exists.
- In model 9 the plane `y = 0` contains nine labels. The caps force the sum of their x coordinates to be 10 plus three times the weight at `(3,0,0)`. This is never divisible by three.

## A parity obstruction on the cube

Model 3 is an affine cube with eight vertices and six face centers. The “interior midpoints” in the comment of `GeoActualCubeCount` are interior to face diagonals and lie on the boundary of the solid. At total mass 20 add the inequalities for the twelve lines, each containing two corners and one midpoint. Each corner is counted three times and each midpoint twice. If the total midpoint weight is M then `60 − M ≤ 48`. All six midpoints therefore reach the point cap two and all twelve lines reach four. The corners form two sets of four in which every pair has total weight two. Every corner is occupied. [Incidence proof](../../lean/TetraStereo/Combinatorics/GeoActualCubeCount.lean)

Consider a rank-two affine projection into a triangle with three nonnegative integer coordinates adding to three. Each coordinate must be nonconstant. Fix the origin of the cube and the three independent displacements to `(0,2,2)`, `(2,0,2)` and `(2,2,2)`. Each displacement has an occupied midpoint. For any projected coordinate, its values at the three endpoints have the same parity as its value at the origin.

For that coordinate every opposite pair of corners has the same sum S. If S were at most one, parity would force the same value at the origin and all three endpoints. That would make the coordinate constant. Hence S is at least two. The three sums together equal six, so each is exactly two. A value of one at the origin would again force the coordinate to be constant. All three values at the origin would have to be even, contradicting their sum of three. [Single-coordinate argument](../../lean/TetraStereo/Combinatorics/GeoActualCubeAxis.lean) and [combined proof](../../lean/TetraStereo/Combinatorics/GeoActualFinal.lean)

## Reproduce the certificate data

Run from the root of the dimension-five package with Python 3.10 or later. The commands compare the generated outputs byte for byte with the archived Lean modules. They start no Lean build. [actual_moments.py](actual_moments.py) and [actual_cube.py](actual_cube.py) specify the selected incidences by zero-based site indices in ten.json.

```bash
set -euo pipefail
python3 -B zakharov/solid/actual_filter.py | cmp - lean/TetraStereo/Combinatorics/GeoActualFilterData.lean
python3 -B zakharov/solid/actual_moments.py | cmp - lean/TetraStereo/Combinatorics/GeoActualFilterMoments.lean
python3 -B zakharov/solid/actual_cube.py | cmp - lean/TetraStereo/Combinatorics/GeoActualCubeSites.lean
```
