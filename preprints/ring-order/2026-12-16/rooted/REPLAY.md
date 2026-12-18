# Verifying the rooted and symmetry proofs

The target `TetraStereo.Combinatorics.FourLawVLocal` imports the entry points `FourLawVResults` and `FourLawVExchange` through its dependencies. Its [plan](evidence/build.plan) selected **421 local modules** from the development tree of 436. The reproduction archive contains the 421 selected sources, including 392 unchanged dependencies from the preceding releases. No dependency cache or Git metadata is included.

* The [focused build](evidence/build.log) used the bounded helper with cached dependencies, one Lean thread, 5 GiB aggregate memory and swap disabled for the process tree.
* The [29 additions](evidence/modules.txt) contain 98 named theorem declarations and 51 kernel-authority commands, including repeated checks. The [source hashes](evidence/compiled.sha256) matched after compilation and after [separate kernel replay](evidence/replay.log). The axiom reports for the final theorems contain only `propext`, `Classical.choice` and `Quot.sound`. This is a replay using Lean's own kernel.
* The logs retain per-run job counts. The command below compares the selected module names, independent of the number of unselected files.
* Lean 4.28.0 and Mathlib v4.28.0 at `8f9d9cff6bd728b17a24e163c9402775d9e6a365` are pinned by the supplied toolchain and manifest. The same Mathlib commit was used for the build.

## Reproduce

Start in the `ring-order-rooted` directory of a fresh archive extraction with Python 3, Git, Bash and the pinned toolchain. Read `docs/BUILDING.md` before building. Use a Linux cgroup v2 system with the user systemd manager available. Provision the pinned Mathlib dependencies and cache under aggregate protection. The helper uses the local Git index to discover Lean files.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
sha256sum -c evidence/compiled.sha256
git init -q
git add --intent-to-add TetraStereo
target=TetraStereo.Combinatorics.FourLawVLocal
python3 -B tools/build_lean_project_bounded.py --check --module "$target" > selected.plan
grep '^  TetraStereo\.' evidence/build.plan | sort > expected.txt
grep '^  TetraStereo\.' selected.plan | sort | diff -u expected.txt -
test "$(wc -l < expected.txt)" -eq 421
```

The wrapper verifies the actual memory and swap settings before invoking any command. If an aggregate limit cannot be established, do not build. A cold cache can require more than one timed invocation. Keep the cache and resume the same focused target.

```bash
set -euo pipefail
bash tools/under_scope.sh python3 -B tools/build_lean_project_bounded.py --module "$target"
mapfile -t modules < evidence/modules.txt
test "${#modules[@]}" -eq 29
bash tools/under_scope.sh lake env leanchecker -v "${modules[@]}"
sha256sum -c evidence/compiled.sha256
```

The optional [finite audit](FINITE.md) uses Python and has a separate status from the Lean modules.

The archive reproduces the proof. It makes no claim to reproduce an independent historical assessment, chemical experiment or optimality proof for the constant over all primes.
