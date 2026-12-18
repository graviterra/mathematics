# Reproducing the direction and growth proofs

The [focused plan](evidence/build.plan) selected 490 local Lean modules from a working tree of 505. The archive contains exactly the selected sources. The [19 additions](evidence/modules.txt) contain 71 theorem declarations and 60 kernel-authority checks, including repeated checks. All 19 were compiled using the bounded helper and independently replayed with Lean's own kernel. See the [build log](evidence/build.log), [recorded hashes](evidence/compiled.sha256) and [kernel log](evidence/replay.log). Compilation used the local cache of dependencies. The final axiom reports list only propext, Classical.choice and Quot.sound.

The [finite calculations](TURN.md) are separate. The theorem reversal29 proves a conditional statement. The external calculation verifies its rank and interval hypotheses. Only the implication is kernel-checked. The universal six-site upper bound remains open.

Download [the proof archive](reproduction.zip), extract it and start in the ring-order-direction directory. The supplied toolchain and manifest pin Lean and Mathlib to 4.28.0. Read docs/BUILDING.md before building. Use the bounded wrapper on a machine with Linux cgroup v2 and a working user systemd manager. Provision the pinned dependencies and cache under aggregate memory protection. Do not start a build without an enforced aggregate cap. The helper uses the local Git index to discover sources.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
sha256sum -c evidence/compiled.sha256
git init -q
git add --intent-to-add TetraStereo
target=TetraStereo.Combinatorics.FourLawXResults
python3 -B tools/build_lean_project_bounded.py --check --module "$target" > selected.plan
grep '^  TetraStereo\.' evidence/build.plan | sort > expected.txt
grep '^  TetraStereo\.' selected.plan | sort | diff -u expected.txt -
test "$(wc -l < expected.txt)" -eq 490
```

Inspect the plan first. The wrapper verifies a 5 GiB aggregate limit and zero swap for the build process tree. A cold cache can require more than one timed invocation of the same focused target. Preserve the cache.

```bash
set -euo pipefail
bash tools/under_scope.sh python3 -B tools/build_lean_project_bounded.py --module "$target"
mapfile -t modules < evidence/modules.txt
test "${#modules[@]}" = 19
bash tools/under_scope.sh lake env leanchecker -v "${modules[@]}"
sha256sum -c evidence/compiled.sha256
```

The finite enclosures have their own check. Run it from the same directory with Python 3 and NumPy. The machine integers are bounded in the script and the certificate inequalities are checked with assertions.

```bash
set -euo pipefail
sed -n '/^```python$/,/^```$/p' TURN.md | sed '1d;$d' | OPENBLAS_NUM_THREADS=1 python3 -B - > rerun.log
diff -u turn.log rerun.log
```
