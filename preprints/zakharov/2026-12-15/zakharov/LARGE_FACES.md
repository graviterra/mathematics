# How the tetrahedral exclusion is checked

[The main theorem](../lean/TetraStereo/Combinatorics/GeoFaceBound.lean) is `Zakharov.Face.Chart.bound`. It proves that every valid assignment of weights to the 20 sites of the integer tetrahedron of side three has total mass at most 42.

A [chart](../lean/TetraStereo/Combinatorics/GeoFaceChart.lean) stores weights from zero to four at the four vertices, twelve directed edge sites and four facet centers. Only off-diagonal edge entries count. For every ordering of the four vertices, the corresponding triangle must pass three four-site edge tests and three centered-line tests. A triangle of mass at least 19 must also occur in the supplied lift list. The theorem uses no further plane caps.

This chart calculation is an intermediate implication with stronger line tests. The [actual-family proof](ACTUAL_FACES.md) handles the weaker hypotheses obtained from recurring families. The [geometric proof](CLOSURE.md) supplies the required table coverage.

## Reproduce the three generated Lean inputs

Use Python 3.10 or later with the standard library. From the package root, run the following Bash commands. These compare files byte for byte and do not start a Lean build.

```bash
set -euo pipefail
lean_dir=lean/TetraStereo/Combinatorics
python3 -B zakharov/generate_face.py | cmp - "$lean_dir/GeoFaceData.lean"
python3 -B zakharov/pack_fast.py | cmp - "$lean_dir/GeoFaceFast.lean"
python3 -B zakharov/pack_rows.py | cmp - "$lean_dir/GeoFaceInput.lean"
```

Each generator also accepts a directory argument, for example `python3 -B zakharov/pack_rows.py zakharov`. The directory must contain [check_spokes.py](check_spokes.py) and the two tables [fasttables19.txt](tables/fasttables19.txt) and [fasttables20.txt](tables/fasttables20.txt) under `tables/`. By default it uses the directory of the generators. The checker verifies the populations and digests of the tables before either row generator packs them. The line-predicate generator only needs the checker. Each script writes one complete Lean module to standard output.

## What Lean checks

1. [GeoFaceInput](../lean/TetraStereo/Combinatorics/GeoFaceInput.lean) records all 2,604 ordered rows as base-five integers, grouped for fast lookup. [GeoFaceLift](../lean/TetraStereo/Combinatorics/GeoFaceLift.lean) proves that each listed row passing the line tests has a symmetry among the 375 anchor entries and contributes the required bit to the side table.
2. [GeoFaceFast](../lean/TetraStereo/Combinatorics/GeoFaceFast.lean) checks the cached masks against the explicit line tests. [GeoFaceLocal](../lean/TetraStereo/Combinatorics/GeoFaceLocal.lean) derives the corresponding score bit for every legal pair of spoke states and center weight.
3. [GeoFaceCore](../lean/TetraStereo/Combinatorics/GeoFaceCore.lean) checks that scores potentially contributing to a triple of total mass at least 43 are covered by the prepared graphs. [GeoFace](../lean/TetraStereo/Combinatorics/GeoFace.lean) combines the checks on all 1,875 anchor and apex instances with the existing triangle exclusion.
4. [GeoFaceBound](../lean/TetraStereo/Combinatorics/GeoFaceBound.lean) derives the existence of a facet of mass at least 19 whenever the total reaches 43. The proof selects a maximum, normalizes its orientation and constructs the three actual side rows. The previous steps then give a contradiction.

All finite equality checks here use kernel reduction. Reproducing the Python output verifies its correspondence to the archived text inputs. The Lean proof checks the mathematical implications of the definitions in those modules.
