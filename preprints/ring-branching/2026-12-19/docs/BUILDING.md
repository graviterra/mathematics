# Bounded verification of this edition

The archive contains project sources and the dependency lock file for Lean 4.28.0. External packages and compiled artifacts are omitted. Extract the ZIP into a fresh directory and work from its root. Check its hashes and prepare an isolated Git index for the helper's file discovery.

```bash
sha256sum --check --quiet SHA256SUMS
git init -q
git add --intent-to-add -- TetraStereo
set -euo pipefail
for group in ring spin; do
  args=()
  while IFS= read -r module; do args+=(--module "$module"); done < "verification/$group.targets"
  python3 -B tools/build_lean_project_bounded.py --check "${args[@]}" > "$group.plan"
  diff -u "verification/$group.modules" <(awk '/^  TetraStereo[.]/{print $1}' "$group.plan" | LC_ALL=C sort)
done
```

The two selections contain 371 and 358 project modules, respectively. They overlap in 96 prerequisites. A plan check performs no compilation.

Before compiling, provide the pinned Lean toolchain and external dependency cache. Use an enforced aggregate memory limit on the entire process tree. A thread count, timeout or per-process limit is insufficient. Only use a host with adequate headroom and working memory control. The following Linux example checks the effective cgroup limits and runs the two previously inspected selections serially.

```bash
set -euo pipefail
for group in ring spin; do
  args=()
  while IFS= read -r module; do args+=(--module "$module"); done < "verification/$group.targets"
  systemd-run --user --scope --expand-environment=no --property=MemoryMax=4G --property=MemorySwapMax=0 \
    bash -ec '
      grp="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
      test "$(cat "$grp/memory.max")" = 4294967296
      test "$(cat "$grp/memory.swap.max")" = 0
      exec python3 -B tools/build_lean_project_bounded.py "$@"
    ' _ "${args[@]}"
done
```

If the aggregate limit cannot be enforced, stop after planning. Avoid umbrella builds. The public package uses a library-only Lake configuration. It excludes the unrelated development CLI target.

## Additional checks

The symbolic spin calculation requires SymPy 1.14.0. The optional unconstrained conformer comparison uses RDKit 2025.09.6. Run each command in a Python environment with the corresponding package.

```bash
python3 -B validation/check_spin_mirror_family.py
python3 -B docs/papers/ring-branching/contacts.py
```

Compare with [the symbolic output](../verification/mirror.txt) and [the example contact data](../assets/ring-chemistry/contacts.json). Numerical results can depend on the platform. Neither calculation enters the Lean proofs.
