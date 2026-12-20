#!/usr/bin/env bash
# Run from a fresh extraction of the proof ZIP, only after reading REPLAY.md.
set -euo pipefail
cd -- "$(dirname -- "$0")"
mode=${1:-}
if [[ $# != 1 || ( $mode != plan && $mode != verify ) ]]; then
  echo 'Usage: bash replay.sh plan | bash replay.sh verify' >&2
  exit 2
fi
if [[ -e .lake || -L .lake ]]; then
  echo 'A fresh directory without a .lake tree is required.' >&2
  exit 1
fi
sha256sum -c --quiet SHA256SUMS
if [[ ! -d .git ]]; then
  if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    echo 'Extract in a fresh directory outside other Git worktrees.' >&2
    exit 1
  fi
  git init -q
  git add TetraStereo lean-toolchain lakefile.lean lake-manifest.json tools
fi
test "$(git rev-parse --show-toplevel)" = "$(pwd -P)"
opts=()
while read -r n; do opts+=(--module "$n"); done < verification/all.txt
helper=(python3 -B tools/build_lean_project_bounded.py)
compare_plan() {
  local expected=$1
  shift
  "${helper[@]}" --check "$@" | diff -u "$expected" -
}
compare_plan plan.log "${opts[@]}"
compare_plan verification/endpoint.plan --module TetraStereo.HollowAverkov
compare_plan verification/additions.plan --module TetraStereo.HollowSharpProjection --module TetraStereo.HollowLiteral
if [[ $mode = plan ]]; then
  cat plan.log
  head -n 2 verification/endpoint.plan
  head -n 2 verification/additions.plan
  exit 0
fi

c=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
limit=$(cat "$c/memory.max")
[[ $limit =~ ^[0-9]+$ && $limit -le 19327352832 && $limit -gt 0 ]]
test "$(cat "$c/memory.swap.max")" = 0
printf 'memory.max=%s memory.swap.max=0\n' "$limit"
date -u
export LEAN_NUM_THREADS=1 LAKE_NO_CACHE=true LAKE_ARTIFACT_CACHE=false
export LAKE_CACHE_DIR= MATHLIB_NO_CACHE_ON_UPDATE=1
unset LEAN_PATH LEAN_SRC_PATH LEAN LEAN_SYSROOT ELAN_TOOLCHAIN LAKE_HOME
check_toolchain() {
  local version
  version=$("$@" --version)
  echo "$version"
  [[ $version == "Lean (version 4.28.0,"*"commit 7e01a1bf5c70fc6167d49c345d3bf80596e9a79b, Release)" ]]
}
check_toolchain lean
check_dep() {
  local dst=$1 rev=$2 actual status
  actual=$(git -C "$dst" rev-parse HEAD)
  status=$(git -C "$dst" status --porcelain)
  test "$actual" = "$rev"
  test -z "$status"
}
mkdir -p .lake/packages
export npm_config_cache=$PWD/.lake/npm-cache
while read -r name revision url; do
  dst=.lake/packages/$name
  git init -q "$dst"
  git -C "$dst" remote add origin "$url"
  git -C "$dst" fetch --no-tags --depth=1 origin "$revision"
  git -C "$dst" checkout -q --detach "$revision"
  check_dep "$dst" "$revision"
  echo "$name $revision"
done < verification/deps.txt
artifact=$(find .lake -type f \( -name '*.olean*' -o -name '*.ilean' \) -print -quit)
test -z "$artifact"
(cd .lake/packages/proofwidgets && lake --no-cache build widgetJsAll)
test ! -e .lake/build
test ! -e .lake/bounded-release-progress.json
artifact=$(find . -type f \( -name '*.olean*' -o -name '*.ilean' \) ! -path '*/.lake/config/*' -print -quit)
test -z "$artifact"
check_toolchain lake env lean
echo 'No compiled Lean modules on entry'
"${helper[@]}" "${opts[@]}"
python3 -B tools/check_replay_inputs.py .
sha256sum --quiet -c SHA256SUMS
mapfile -t modules < <(sed -n 's/^  //p' plan.log)
test "${#modules[@]}" = 140
lake env leanchecker -v "${modules[@]}"
echo 'All local modules replayed'
lake env leanchecker --fresh -v TetraStereo.HollowAverkov
echo 'Fresh replay of Averkov and imports passed'
lake env lean --run tools/Audit.lean "${modules[@]}"
while read -r name revision url; do
  check_dep ".lake/packages/$name" "$revision"
done < verification/deps.txt
sha256sum --quiet -c SHA256SUMS
cat "$c/memory.peak" "$c/memory.events"
date -u
