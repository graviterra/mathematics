#!/usr/bin/env bash
# Use a prepared TetraStereo checkout with the pinned Lean and Mathlib cache.
set -euo pipefail
here=$(dirname "$(realpath "$0")")
root=$(realpath "${1:?Pass a prepared TetraStereo checkout}")
shift
helper="$root/tools/build_lean_project_bounded.py"
for file in lean-toolchain lake-manifest.json; do cmp "$root/$file" "$here/$file"; done
mode=plan
case "${1:-}" in --run|--test) mode=$1; shift;; esac
test "$#" -gt 0
mkdir -p "$root/tmp"
temp=$(mktemp -d "$root/tmp/replication-proof.XXXXXXXX")
echo "Isolated replay $temp"
mkdir -p "$temp/.lake" "$temp/TetraStereo/Replication"
ln -s "$root/.lake/packages" "$temp/.lake/packages"
cp "$here"/{lean-toolchain,lakefile.lean,lake-manifest.json} "$temp/"
cd "$temp"
targets=()
for name in "$@"; do
  [[ "$name" =~ ^[A-Z][a-zA-Z0-9]*$ ]]
  cp "$here/TetraStereo/Replication/$name.lean" TetraStereo/Replication/
  targets+=(--module "TetraStereo.Replication.$name")
done
while read -r dep; do
  file="${dep//.//}.lean"
  if ! test -s "$file"; then echo "Include missing local dependency $dep"; exit 1; fi
done < <(awk '/^(public )?import TetraStereo[.]/ {print ($1 == "public" ? $3 : $2)}' TetraStereo/Replication/*.lean | sort -u)
sha256sum TetraStereo/Replication/*.lean > sources.sha256
cat sources.sha256
while read -r dep; do
  test "$dep" != Mathlib
  file="$root/.lake/packages/mathlib/.lake/build/lib/lean/${dep//.//}.olean"
  if ! test -s "$file"; then echo "Missing cached $dep"; exit 1; fi
done < <(awk '/^(public )?import Mathlib/ {print ($1 == "public" ? $3 : $2)}' TetraStereo/Replication/*.lean | sort -u)
git init -q
git add -f TetraStereo
python3 -B "$helper" --project-root "$temp" "${targets[@]}" --check | tee plan.log
grep -Fx "bounded Lean build: dependency selection contains $# modules" plan.log >/dev/null
test "$mode" != plan || exit 0
systemd-run --user --quiet --scope -p MemoryMax=3G -p MemorySwapMax=0 -p RuntimeMaxSec=1500s bash -euc '
  cg="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
  test "$(cat "$cg/memory.max")" = 3221225472
  test "$(cat "$cg/memory.swap.max")" = 0
  echo "MemoryMax=3221225472 MemorySwapMax=0"
  export LEAN_NUM_THREADS=1
  mode=$1; helper=$2; shift 2
  python3 -B "$helper" --project-root "$PWD" "$@"
  if test "$mode" = --run; then
    while (( $# )); do
      lake env leanchecker -v "$2"
      shift 2
    done
  fi
  echo "MemoryPeak=$(cat "$cg/memory.peak") SwapPeak=$(cat "$cg/memory.swap.peak")"
' _ "$mode" "$helper" "${targets[@]}" 2>&1 | tee replay.log
test "$mode" = --run || exit 0
for name in "$@"; do
  grep -Fx "replaying TetraStereo.Replication.$name" replay.log
  expected=$(grep -c "^#print axioms " "TetraStereo/Replication/$name.lean")
  test "$expected" -gt 0
  test "$(grep -E "^info: TetraStereo/Replication/$name[.]lean:.*(depends on axioms:|does not depend on any axioms)" replay.log | sort -u | wc -l)" = "$expected"
done
if grep -E "sorryAx|uses .sorry.|Lean\.ofReduceBool|Lean\.trustCompiler|^error:" replay.log; then exit 1; fi
if grep "depends on axioms:" replay.log | grep -Ev "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$"; then exit 1; fi
sha256sum --check sources.sha256
for name in "$@"; do
  cmp "TetraStereo/Replication/$name.lean" "$here/TetraStereo/Replication/$name.lean"
done
echo "Verified $# modules from the same source snapshot"
