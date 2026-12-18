#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in ""|--run) ;; *) exit 2;; esac
project=$(realpath "${TETRASTEREO_ROOT:-../../..}")
helper="$project/tools/build_lean_project_bounded.py"
test -f "$helper"
grep -Fxq 'leanprover/lean4:v4.28.0' "$project/lean-toolchain"
mkdir -p "$project/tmp/constant-round2"
temp=$(mktemp -d "$project/tmp/four-directions.XXXXXXXX")
mkdir -p "$temp/.lake" "$temp/TetraStereo/Combinatorics"
ln -s "$project/.lake/packages" "$temp/.lake/packages"
cp "$project"/{lean-toolchain,lake-manifest.json} "$temp/"
printf '%s\n' 'import Lake' 'open Lake DSL' 'package «TetraStereo» where' 'require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.28.0"' 'lean_lib TetraStereo where' >"$temp/lakefile.lean"
name=FourDirections
cp "$name.lean" "$temp/TetraStereo/Combinatorics/"
cd "$temp"
git init -q
git add -f TetraStereo
target="TetraStereo.Combinatorics.$name"
python3 -B "$helper" --project-root "$temp" --module "$target" --check | tee "$name.plan"
test "$(sed -n 's/^  \(TetraStereo\..*\)$/\1/p' "$name.plan")" = "$target"
test "${1:-}" = --run || exit 0
exec 9>"$project/tmp/constant-round2/lean.lock"
flock 9
    systemd-run --user --quiet --scope -p MemoryMax=4G -p MemorySwapMax=0 -p RuntimeMaxSec=450s bash -euc '
      cg="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
      test "$(cat "$cg/memory.max")" = 4294967296
      test "$(cat "$cg/memory.swap.max")" = 0
      export LEAN_NUM_THREADS=1
      echo "MemoryMax=4294967296 MemorySwapMax=0"
      python3 -B "$1" --project-root "$2" --module "$3"
      lake env leanchecker -v "$3"
      echo "MemoryPeak=$(cat "$cg/memory.peak") SwapPeak=$(cat "$cg/memory.swap.peak")"
    ' _ "$helper" "$temp" "$target" 2>&1 | tee "$name.log"
    grep -Fx "replaying $target" "$name.log"
