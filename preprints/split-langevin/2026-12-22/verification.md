# Verification and reproduction

[Download the source archive](reproduction.zip) · [Release checksums](../../../verification/records/split-langevin.sha256) · [Archived audit output](evidence/combined.log) · [Hashes of the 243 Lean files](evidence/combined.replay.sha256)

[Manuscripts](README.md) · [Result-by-result coverage](claims.md) · [Adversarial checks](review.md)

The export contains the 243 local Lean modules, three PDFs and their TeX inputs, the original numerical programs, project metadata and selected logs. The numerical programs are unchanged from the preceding edition. There are no vendored dependencies or compiled objects. Run the commands from the root of a separate extraction.

## Check the record

~~~bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c verification/combined.replay.sha256
cd verification
diff -u combined.plan second.plan
grep -F 'Checked 2931 theorem entries in 242 local modules' combined.log second.log
test "$(LC_ALL=C sort -u combined.imports | wc -l)" -eq 243
for part in base paths turns grid laws joint; do
  diff -u "$part.imports" <(sed -n 's/^replaying //p' "$part.replay.log")
done
diff -u <(LC_ALL=C sort combined.imports) \
  <(cat {base,paths,turns,grid,laws,joint}.imports | LC_ALL=C sort)
diff -u <(LC_ALL=C sort combined.replay.sha256) \
  <(cat {base,paths,turns,grid,laws,joint}.replay.sha256 | LC_ALL=C sort)
cd ..
~~~

Two isolated local build trees ran the same preflighted module plan in stages. They reused local caches and the pinned external dependencies. The source hashes matched the working files and both isolated trees. The two final plans agree byte for byte. All Lean compilation used the repository helper under an enforced scope with a 6 GiB memory ceiling and zero swap. The logs record the checked limits.

[SwitchAudit](lean/TetraStereo/Engine/RingRotorSplitSwitchAudit.lean) imports the entire mathematical development. It rejects local axioms and checks the transitive axioms of all 2,931 theorem entries, including private and generated declarations, in its 242 local imports. Only `propext`, `Quot.sound` and `Classical.choice` occurred. The additional module is the audit itself.

The standalone `leanchecker -v` replay covers 113 + 33 + 33 + 21 + 21 + 22 distinct modules, with separately recorded source manifests. A first 64-module attempt ended by signal 15. All 64 were replayed anew in the last three successful groups, including the audit. The verification archive contains the successful lists and logs. No external dependencies were independently rebuilt or replayed in full. The two builds, dependency audit and kernel replay have different purposes. None checks that a theorem states the desired scientific claim.

## Numeric reproduction

Run in a copy since the three figure programs regenerate plot files. The archived figures suffice for TeX. The reference environment used Python 3.14.4, NumPy 2.3.5, Matplotlib 3.10.7 with the distribution suffix shown in the logs, mpmath 1.3.0 and Tectonic 0.17.0. Floating-point text and PDF metadata can differ across installations.

~~~bash
m=docs/papers/ring-branching/launch-proofs
mkdir -p rerun/mpl
export MPLCONFIGDIR="$PWD/rerun/mpl" OPENBLAS_NUM_THREADS=1
python3 -B "$m/launch-transition/reproduce.py" > rerun/numerical.log
python3 -B "$m/launch-transition/response.py" > rerun/response.log
python3 -B "$m/brownian-switching/check.py" > rerun/check.log
for f in adversarial independent prediction; do
  python3 -B "$m/$f.py" > "rerun/$f.log"
done
for f in numerical response check adversarial independent prediction; do
  diff -u "verification/$f.log" "rerun/$f.log"
done
m=docs/papers/ring-branching/switch-proofs
tectonic -X compile --outdir rerun "$m/switch-proofs.tex"
for f in launch-transition brownian-switching; do
  tectonic -X compile --outdir rerun "$m/$f/$f.tex"
done
~~~

All six captured outputs and five generated figure files matched the earlier snapshot byte for byte. The additional checks use different representations.

* [adversarial.py](numerics/adversarial.py) eliminates the velocity gaps in a tridiagonal form and compares chronological transfer products. It checks 363 positive-length words in 12 settings, including zero damping as an algebraic control. The complementary range bound is stronger than one in 1,092 of the 4,356 cases. The small-noise bound applies in 3,272. The test adds 24,384 binary comparisons, one exact suffix erasure, a wrong-calibration control and two quadratures. The latter use finite cutoffs at 85 decimal places of working precision.
* [independent.py](numerics/independent.py) forms the full covariance and solves by rational elimination for 4,356 words in each orientation plus 384 binary readings. Those are 9,096 comparisons, with repetitions under reciprocal exchange. A forward Kalman filter checks the same pseudo-random schedules used for the figures. A separate conditional time-variance calculation checks the bias constant.
* [prediction.py](numerics/prediction.py) uses rational first-step equations, then separately simulates 65,536 independent walks at each of four integer ranges. Its standard errors are for paired loss ratios. It uses first visits and no time cap. This tests a lattice analogue. It cannot certify a conditional Brownian law or a molecular trajectory.

## Repeat the focused kernel check

Read [the build rules](BUILDING.md) first. The helper reads the Git index. Initialize one only in the new extraction, never in an existing checkout. Provision the pinned toolchain and matching dependencies with enforced aggregate limits. Stop before compilation if the process-tree limit is unavailable. This procedure avoids an umbrella build.

~~~bash
git init -q
git add -- TetraStereo
mod=TetraStereo.Engine.RingRotorSplitSwitchAudit
helper=tools/build_lean_project_bounded.py
python3 -B "$helper" --project-root . --check --module "$mod" > extracted.plan
diff -u verification/combined.plan extracted.plan
awk '/^  TetraStereo\./{print $1}' extracted.plan > extracted.order
diff -u verification/combined.imports extracted.order

switch_proof_scope() {
  systemd-run --user --scope --expand-environment=no \
    --property=MemoryMax=6G --property=MemorySwapMax=0 bash -ec '
      group="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
      test "$(cat "$group/memory.max")" = 6442450944
      test "$(cat "$group/memory.swap.max")" = 0
      exec "$@"
    ' _ "$@"
}
switch_proof_scope python3 -B "$helper" --project-root . --module "$mod"
switch_proof_scope bash -ec '
  export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD/.lake/build/lib/lean"
  for lib in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
  done
  while read -r module; do
    leanchecker -v "$module" </dev/null
  done < extracted.order
' > fresh-replay.log 2>&1
diff -u extracted.order <(sed -n 's/^replaying //p' fresh-replay.log)
~~~
