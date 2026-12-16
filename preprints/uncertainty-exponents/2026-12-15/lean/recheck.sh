#!/usr/bin/env bash
# Replay only the declarations in the isolated theorem closure. No compilation.
set -euo pipefail
here=$(dirname "$(realpath "$0")")
cd "${1:?Expected the isolated checkout used for the Lean replay}"
export LC_ALL=C
exec 8>"../uncertainty-exponents-replay.lock"
flock 8
tmp=$(mktemp -d)
sed -n 's/^  \(TetraStereo\..*\)$/\1/p' "$here/plan.log" | sort > "$tmp/expected"
find .lake/build/lib/lean -name '*.olean' | sed 's|^.lake/build/lib/lean/||;s|/|.|g;s|\.olean$||' | sort > "$tmp/actual"
cmp "$tmp/expected" "$tmp/actual"
test -s "$tmp/expected"
python3 -B "$here/tools/check_replay_inputs.py" "$PWD"
systemd-run --user --quiet --scope --property=MemoryMax=4G --property=MemorySwapMax=0 --property=RuntimeMaxSec=120min bash -euc '
  group="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
  test "$(cat "$group/memory.max")" = 4294967296
  test "$(cat "$group/memory.swap.max")" = 0
  echo "MemoryMax=$(cat "$group/memory.max") MemorySwapMax=$(cat "$group/memory.swap.max")"
  export LEAN_NUM_THREADS=1
  status=0
  lake env leanchecker -v TetraStereo || status=$?
  echo "MemoryPeak=$(cat "$group/memory.peak") SwapPeak=$(cat "$group/memory.swap.peak")"
  exit "$status"
' 2>&1 | tee "$tmp/replay.log"
sed -n 's/^replaying //p' "$tmp/replay.log" | sort > "$tmp/verified"
cmp "$tmp/expected" "$tmp/verified"
echo "Kernel replay matched all $(wc -l < "$tmp/verified") modules"
