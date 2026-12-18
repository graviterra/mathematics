# Reproducing the return and obstruction proofs

The [focused plan](evidence/build.plan) selected 471 local Lean modules from a working tree of 486. The archive contains exactly the selected sources. The [15 additions](evidence/modules.txt) contain 84 theorem declarations and 46 kernel-authority checks, including repeated checks. All 15 were compiled using the bounded helper and independently replayed with Lean's own kernel. See the [build log](evidence/build.log), [recorded hashes](evidence/compiled.sha256) and [kernel log](evidence/replay.log). Compilation used the local cache of dependencies. The final axiom reports list only propext, Classical.choice and Quot.sound.

The [finite calculations](EXAMPLES.md) are separate. They do not enter the proofs as assumptions and are not kernel-checked. The universal six-site upper bound remains open.

Start in a fresh extraction of ring-order-return. The supplied toolchain and manifest pin Lean and Mathlib to 4.28.0. Read docs/BUILDING.md before building. Use the bounded wrapper on a machine with Linux cgroup v2 and a working user systemd manager. Provision the pinned dependencies and cache under aggregate memory protection. Do not start a build without an enforced aggregate cap. The helper uses the local Git index to discover sources.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
sha256sum -c evidence/compiled.sha256
git init -q
git add --intent-to-add TetraStereo
target=TetraStereo.Combinatorics.FourLawWResults
python3 -B tools/build_lean_project_bounded.py --check --module "$target" > selected.plan
grep '^  TetraStereo\.' evidence/build.plan | sort > expected.txt
grep '^  TetraStereo\.' selected.plan | sort | diff -u expected.txt -
test "$(wc -l < expected.txt)" -eq 471
```

Inspect the plan first. The wrapper verifies a 5 GiB aggregate limit and zero swap for the build process tree. A cold cache can require more than one timed invocation of the same focused target. Preserve the cache.

```bash
set -euo pipefail
bash tools/under_scope.sh python3 -B tools/build_lean_project_bounded.py --module "$target"
mapfile -t modules < evidence/modules.txt
test "${#modules[@]}" = 15
bash tools/under_scope.sh lake env leanchecker -v "${modules[@]}"
sha256sum -c evidence/compiled.sha256
```

The earlier [decoder note](DECODER.md) and [previous finite audit](FINITE.md) are included for context. The current proof and experiments can be checked without repeating the large enumeration.
