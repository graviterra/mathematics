#!/usr/bin/env bash
# Only exact, local, standard-library checks. No Lean invocation.
set -euo pipefail
export PYTHONUTF8=1
cd "$(dirname "$(realpath "$0")")"
scratch=$(mktemp -d)
echo "Replay directory $scratch"
(cd evidence && sha256sum --check reproduction.zip.sha256)
unzip -q evidence/reproduction.zip -d "$scratch"
(cd "$scratch/study" && sha256sum --quiet --check SHA256SUMS)
python3 -B zakharov/check_spokes.py --tables zakharov/tables \
    --compare lean/TetraStereo/ZakharovExceptional.lean
python3 -B zakharov/pack_cases.py zakharov/tables >"$scratch/Facets.lean"
cmp "$scratch/Facets.lean" lean/TetraStereo/Combinatorics/Facets.lean
echo "Matched all prepared facet certificates"
if [[ "${1:-}" == --derive ]]; then
    PYTHONPATH="$scratch/study" python3 -B zakharov/check_spokes.py \
        --compare lean/TetraStereo/ZakharovExceptional.lean
    echo "Matched regenerated table digests and exceptional instances"
elif [[ "$#" != 0 ]]; then
    echo 'Optional argument is --derive' >&2
    exit 2
fi
lean_dir=lean/TetraStereo/Combinatorics
python3 -B zakharov/generate_face.py | cmp - "$lean_dir/GeoFaceData.lean"
python3 -B zakharov/pack_fast.py | cmp - "$lean_dir/GeoFaceFast.lean"
python3 -B zakharov/pack_rows.py | cmp - "$lean_dir/GeoFaceInput.lean"
echo "Matched all three face generators"
solid=zakharov/solid
generated="$scratch/solid"
mkdir "$generated"
PYTHONPATH="$scratch/study" python3 -B "$solid/ten.py" | cmp - "$solid/ten.json"
for program in gen nines witness; do
    python3 -B "$solid/$program.py" "$solid/ten.json" "$generated"
done
python3 -B "$solid/covers.py" >"$generated/GeoCovers.lean"
python3 -B "$solid/write_slices.py" "$generated"
python3 -B "$solid/write_pairs.py" "$generated"
python3 -B zakharov/actual_fast.py >"$generated/GeoActualFast.lean"
python3 -B zakharov/actual_catalog.py zakharov/tables >"$generated/GeoActualCatalog.lean"
python3 -B zakharov/actual.py zakharov/tables "$generated"
python3 -B "$solid/half_grid.py" "$generated"
python3 -B "$solid/actual_filter.py" >"$generated/GeoActualFilterData.lean"
python3 -B "$solid/actual_moments.py" >"$generated/GeoActualFilterMoments.lean"
python3 -B "$solid/actual_cube.py" >"$generated/GeoActualCubeSites.lean"
python3 -B "$solid/GeoTinyMask.py" >"$generated/GeoTinyMask.lean"
python3 -B "$solid/GeoPointMask.py" >"$generated/GeoPointMask.lean"
python3 -B "$solid/write_spatial.py" "$generated"
PYTHONPATH="$scratch/study" python3 -B "$solid/write_bands.py" "$generated"
python3 -B "$solid/pyramid.py" "$generated"
python3 -B "$solid/pyramid_lookup.py" "$lean_dir" >"$scratch/indices"
sed -n '/^def indices /,/\]\]$/p' "$lean_dir/PitOutput.lean" | cmp - "$scratch/indices"
files=("$generated"/*.lean)
test "${#files[@]}" = 123
for file in "${files[@]}"; do
    cmp "$file" "$lean_dir/$(basename "$file")"
done
echo "Matched the twelve point lists, 5827 obstruction inputs and 123 generated Lean modules plus the pyramid index"
