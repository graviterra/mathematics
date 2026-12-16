# Verifying the Fourier supplement

The target `TetraStereo.Combinatorics.FourLawFScale` imports `FourLawFUpper`. Its [plan](evidence/build.plan) selected **314 local modules** from the development tree of 329. The reproduction archive contains the 314 selected sources, including the 294 unchanged dependencies from the original order package. No dependency cache or Git metadata is included.

* The [focused build](evidence/build.log) used the bounded helper with cached dependencies, one Lean thread, 5 GiB aggregate memory and swap disabled for the process tree. [Upper-bound build](evidence/upper.log) · [Abelian reconstruction build](evidence/abelian.log)
* The [20 additions](evidence/modules.txt) contain 66 named theorem declarations and 29 kernel-authority commands, including repeated checks. The [source hashes](evidence/compiled.sha256) matched after compilation and after [separate kernel replay](evidence/replay.log). The axiom reports for the final theorems contain only `propext`, `Classical.choice` and `Quot.sound`. This is a replay using Lean's own kernel.
* The logs retain per-run job counts. Earlier intermediate targets had fewer local sources. The command below compares the selected module names, independent of the number of unselected files.
* Lean 4.28.0 and Mathlib v4.28.0 at `8f9d9cff6bd728b17a24e163c9402775d9e6a365` are pinned by the supplied toolchain and manifest. The same Mathlib commit was used for the build.

## Reproduce

Start in the `ring-order-fourier` directory of a fresh archive extraction with Python 3, Git, Bash and the pinned toolchain. Read `docs/BUILDING.md` before building. Use a Linux cgroup v2 system with the user systemd manager available. Provision the pinned Mathlib dependencies and cache under aggregate protection. The helper uses the local Git index to discover Lean files.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
sha256sum -c evidence/compiled.sha256
git init -q
git add --intent-to-add TetraStereo
target=TetraStereo.Combinatorics.FourLawFScale
python3 -B tools/build_lean_project_bounded.py --check --module "$target" > selected.plan
grep '^  TetraStereo\.' evidence/build.plan | sort > expected.txt
grep '^  TetraStereo\.' selected.plan | sort | diff -u expected.txt -
test "$(wc -l < expected.txt)" -eq 314
```

The wrapper verifies the actual memory and swap settings before invoking any command. If an aggregate limit cannot be established, do not build. A cold cache can require more than one timed invocation. Keep the cache and resume the same focused target.

```bash
set -euo pipefail
bash tools/under_scope.sh python3 -B tools/build_lean_project_bounded.py --module "$target"
mapfile -t modules < evidence/modules.txt
test "${#modules[@]}" -eq 20
bash tools/under_scope.sh lake env leanchecker -v "${modules[@]}"
sha256sum -c evidence/compiled.sha256
```

The archive reproduces the proof. It makes no claim to reproduce an independent historical assessment, chemical experiment or optimality proof for the numerical constants.
