#!/usr/bin/env bash
# Stage an isolated arithmetic proof project. Only package dependencies are reused.
set -euo pipefail
if [[ $# -ne 2 || ( $1 != --check && $1 != --run ) ]]; then
  echo "Usage: bash replay.sh (--check|--run) PATH_TO_MATCHING_LEAN_PROJECT" >&2
  exit 2
fi
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_COMMON_DIR
mode=$1
cache=$(cd -- "$2" && pwd -P)
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
src=$root/formalizations/lean
archive=$root/verification/packages/universal-gauge.zip
helper=$src/tools/build_lean_project_bounded.py
test -d "$cache/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib"
for file in lean-toolchain lakefile.lean lake-manifest.json; do
  cmp "$src/$file" "$cache/$file"
done
# Reject missing, modified or differently pinned package checkouts.
# Reusing the caller's compiled dependency files still assumes a trusted cache.
python3 -B - "$cache" <<'PY'
import json
import subprocess
import sys
from pathlib import Path

cache = Path(sys.argv[1])
manifest = json.loads((cache / "lake-manifest.json").read_text())
for package in manifest["packages"]:
    path = cache / manifest["packagesDir"] / package["name"]
    git = ["git", "--no-optional-locks", "-C", str(path)]
    head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    if head != package["rev"]:
        raise SystemExit(f"Revision mismatch in {path}")
    subprocess.run([*git, "diff", "--quiet", "HEAD", "--"], check=True)
PY
test "$(sha256sum < "$archive" | cut -d' ' -f1)" = 173600938cc9511798bedf326003e306cd3c7ba88f54463afc6602fdf3517968

mkdir -p "$root/tmp"
work=$(mktemp -d "$root/tmp/arithmetic.XXXXXXXX")
echo "Staged project $work" >&2
cd "$work"
mkdir -p .lake TetraStereo/Combinatorics
ln -s "$cache/.lake/packages" .lake/packages
cp "$src"/{lean-toolchain,lakefile.lean,lake-manifest.json} .
cp "$src"/TetraStereo/Combinatorics/Arithmetic*.lean TetraStereo/Combinatorics/
cp "$src"/TetraStereo/KernelOnly.lean TetraStereo/
# The exact transitive project dependencies of UniversalGaugeProbe.
for name in HexagonAlignment HexagonCageAxis HexagonCageCross HexagonCageTest \
  HexagonNormal HexagonStrip UniversalCarbon UniversalCarbonArithmetic \
  UniversalCarbonSegment UniversalGaugeProbe UniversalGaugeTransport \
  UniversalPlaneData UniversalStereo UniversalStereoAlkene UniversalStereoBands \
  UniversalStereoSegments UniversalSyntax; do
  path="TetraStereo/Combinatorics/$name.lean"
  unzip -p "$archive" "$path" > "$path"
done
unzip -p "$archive" TetraStereo/KernelOnly.lean | cmp - TetraStereo/KernelOnly.lean
# The bounded planner uses the tracked sources to form the project graph.
git init -q
git add -f -- TetraStereo
cmd=(python3 -B "$helper" --project-root "$work" --module TetraStereo.Combinatorics.ArithmeticResults)
"${cmd[@]}" --check | tee plan.log
if [[ $mode == --check ]]; then exit 0; fi
cmp plan.log "$root/verification/records/arithmetic.plan"
systemd-run --user --scope --quiet --property=MemoryMax=4G \
  --property=MemorySwapMax=0 --property=RuntimeMaxSec=900s bash -euc '
    cg="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
    test "$(cat "$cg/memory.max")" = 4294967296
    test "$(cat "$cg/memory.swap.max")" = 0
    printf "MemoryMax=%s MemorySwapMax=%s\n" "$(cat "$cg/memory.max")" "$(cat "$cg/memory.swap.max")"
    export LEAN_NUM_THREADS=1
    status=0
    "$@" || status=$?
    printf "MemoryPeak=%s SwapPeak=%s\n" "$(cat "$cg/memory.peak")" "$(cat "$cg/memory.swap.peak")"
    exit "$status"
  ' _ "${cmd[@]}" | tee build.log
