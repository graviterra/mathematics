#!/usr/bin/env bash
# Isolated focused entry points, using a matching pre-populated Mathlib package cache.
# A missing cache, systemd scope, cgroup limit or exact plan stops the replay.
set -euo pipefail
here=$(dirname "$(realpath "$0")")
project=$(realpath "${1:?Expected a prepared Stereolib checkout or matching cache root}")
targets=(TetraStereo.Combinatorics.ShortBoundary TetraStereo.Combinatorics.ShortExceptional TetraStereo.Combinatorics.Hill45 TetraStereo.Combinatorics.ThresholdNumbers TetraStereo.Combinatorics.ScaledThreshold TetraStereo.Combinatorics.CarrierWeights TetraStereo.Combinatorics.ShiftIdeal TetraStereo.Combinatorics.RationalTransfer TetraStereo.Combinatorics.ShortExamples)
helper="$here/tools/build_lean_project_bounded.py"
case "${2:-}" in ""|--run) ;; *) echo 'Use --run or no second argument.' >&2; exit 2;; esac
for input in lakefile.lean lean-toolchain lake-manifest.json; do
    cmp "$project/$input" "$here/$input"
done
test -s "$helper"
while read -r dep; do
    test "$dep" != Mathlib
    file="$project/.lake/packages/mathlib/.lake/build/lib/lean/${dep//.//}.olean"
    test -s "$file" || { echo "Missing cached import $dep" >&2; exit 1; }
done < <(awk '/^import Mathlib/ {print $2}' "$here"/TetraStereo/Combinatorics/*.lean "$here"/TetraStereo/*.lean | sort -u)
mkdir -p "$project/tmp"
temp=$(mktemp -d "$project/tmp/five-numbers.XXXXXXXX")
echo "Isolated directory $temp"
mkdir -p "$temp/.lake"
ln -s "$project/.lake/packages" "$temp/.lake/packages"
cp "$here"/{lean-toolchain,lakefile.lean,lake-manifest.json} "$temp/"
cp -R "$here/TetraStereo" "$temp/"
git init --quiet "$temp"
cd "$temp"
git add -f TetraStereo
args=()
for target in "${targets[@]}"; do
    args+=(--module "$target")
done
python3 -B "$helper" --project-root "$temp" "${args[@]}" --check | tee plan.log
cmp "$here/plan.log" plan.log
git ls-files 'TetraStereo/*.lean' | sed 's|\.lean$||;s|/|.|g' | LC_ALL=C sort -u > sources
sed -n 's/^  \(TetraStereo\..*\)$/\1/p' plan.log | LC_ALL=C sort -u > planned
cmp sources planned
if [[ "${2:-}" != --run ]]; then
    echo "Plan verified. Supply --run after checking the plan."
    exit 0
fi
exec 8>"$project/tmp/empty-simplex-replay.lock"
flock 8
systemd-run --user --quiet --scope --property=MemoryMax=4G --property=MemorySwapMax=0 --property=RuntimeMaxSec=120min bash -euc '
    group="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
    test "$(cat "$group/memory.max")" = 4294967296
    test "$(cat "$group/memory.swap.max")" = 0
    echo "MemoryMax=$(cat "$group/memory.max") MemorySwapMax=$(cat "$group/memory.swap.max")"
    export LEAN_NUM_THREADS=1
    status=0
    helper=$1
    project=$2
    shift 2
    for target in "$@"; do
        python3 -B "$helper" --project-root "$project" --module "$target" || { status=$?; break; }
    done
    echo "MemoryPeak=$(cat "$group/memory.peak") SwapPeak=$(cat "$group/memory.swap.peak")"
    exit "$status"
' _ "$helper" "$temp" "${targets[@]}" 2>&1 | tee build.log
