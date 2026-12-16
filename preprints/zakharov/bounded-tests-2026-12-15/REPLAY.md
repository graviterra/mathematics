# Reproduce the bounded tests

[Statement and limits](README.md) · [Proof map](PROOF.md) · [Exact module plan](lean/plan.log)

## Inputs

The archive carries the proof sources, helper, dependency pins and logs. It requires Lean 4.28.0, Linux cgroup v2 with user systemd scopes, Git, Bash, Python 3.11 or newer and a prepared checkout with the same Mathlib cache. No network fetch is part of the replay. Use a cache root with matching `lean-toolchain`, `lakefile.lean`, `lake-manifest.json` and populated `.lake/packages`. The cache root needs a writable `tmp/` directory. The scripts create a fresh project there.

From a Mathematics checkout, verify the outer archive first.

```bash
sha256sum --check verification/records/zakharov-bounded-tests.sha256
```

Extract the ZIP into an empty directory. Run the following from that directory. The local manifest excludes itself and the outer ZIP.

```bash
sha256sum --check --quiet SHA256SUMS
bash lean/replay.sh "$CACHE_ROOT"
```

## Focused compilation and kernel replay

Inspect the printed dependency plan. The plan check compares the union of the named targets with the inventory and the recorded module order. The compilation command repeats the plan check in a separate fresh checkout.

```bash
set -euo pipefail
log=$(mktemp)
bash lean/replay.sh "$CACHE_ROOT" --run | tee "$log"
project=$(sed -n '1s/^Isolated directory //p' "$log")
bash lean/recheck.sh "$project"
```

The build helper processes the selected targets serially. The checked systemd scope enforces a 4 GiB aggregate limit and zero swap across the helper, Lake, Lean and child processes. The kernel pass runs separately under the same limits. It checks the source files and cached build fingerprints, compares the exact project module inventory, then runs `leanchecker` on those isolated modules. Neither command requests an umbrella build.

## Evidence

The [initial build](evidence/build.log) started with no project objects and compiled all 55 modules of its exact plan. It includes the independent algebraic lemmas as separate focused targets. The [initial kernel pass](evidence/kernel.log) checks the resulting declarations.

The [base plan](evidence/base-plan.log) was then extended by [one example module](lean/TetraStereo/Combinatorics/ShortExamples.lean), with all prior source bytes compared before adding it. Its [19-module dependency plan](evidence/examples-plan.log) reused the first 18 modules and [compiled the example](evidence/examples.log). The [combined kernel pass](evidence/full-kernel.log) covers all 56 modules. The supplied replay script selects the complete set directly from a clean project.

The [trust check](lean/TetraStereo/KernelOnly.lean) rejects any dependency on an axiom outside `propext`, `Classical.choice` and `Quot.sound`. The hypotheses in each theorem remain part of its statement. In particular, the claims about univariate polynomials and counting on faces must be read with the supplied input conditions.

The results on [fixed coordinates](lean/TetraStereo/Combinatorics/ShortHeight.lean) and [catalogue feasibility](lean/TetraStereo/Combinatorics/ShortBoundary.lean) do not require importing the 470-module stabilization proof. The [prior release](https://github.com/graviterra/mathematics/tree/6c64d0fce0300a42effd6cc60604ab2708399fa7/preprints/zakharov/2026-12-15) separately supplies the geometric correspondence and eventual equality.

The [last source changes](evidence/source.patch) updated a comment about the proof status and removed two trailing blank lines. The [focused plan](evidence/refresh-plan.log) and [dependency rebuild](evidence/refresh.log) cover those changes. The [release kernel replay](evidence/release-kernel.log) matches the 56 distributed sources. The package contains 216 kernel-only assertions across the new modules and their dependencies.
