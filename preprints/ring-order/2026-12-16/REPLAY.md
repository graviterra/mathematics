# Verification and reproduction

## Proof evidence

Lean 4.28.0 and Mathlib v4.28.0 are pinned. The [entry plan](evidence/FourLawResults.plan) records the working laboratory's 309 local modules, of which 294 are selected by the focused target. This extraction contains exactly those 294 source modules. The 279 previous dependencies were byte-compared against the earlier ring-measurement-hierarchy extraction. The 15 new FourLaw modules contain 73 public and 3 private theorem declarations. There are 48 kernel-authority commands in those modules including 23 in the results file, with repetitions.

* [Final build](evidence/FourLawResults.log) succeeded with warnings treated as errors. Cached dependencies were retained. Separate build logs for the new modules are in the same directory. Intermediate working plans had different totals as files were added.
* [Compiled hashes](evidence/compiled.sha256) identify the new source files at compile time.
* [Lean kernel replay](evidence/law-replay.log) succeeded separately for all 15 new modules. The printed axiom lists use only propext, Classical.choice and Quot.sound. The checker uses Lean's own kernel. The Fourier bound in the manuscript has additional paper arguments.
* Each build and replay had a 5 GiB aggregate memory limit with swap disabled for the whole process tree. Per-invocation cgroup paths have been removed from logs.

## Independent numerical checks

Run in a fresh extraction with Bash and Python 3.10 or later, without optimization flags. The programs use only the standard library.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
sha256sum -c evidence/compiled.sha256
python3 -B examples.py | diff -u examples.txt -
python3 -B census.py 21 | diff -u census.txt -
python3 -B direct.py | diff -u direct.txt -
```

In the census, a decimal mask represents marked positions by its set bits, starting at zero. The witness column records one pair that survived the last insufficient order. Its two orbit representatives can differ from the particular words used in a formal proof. The direct calculation independently constructs orbits and compares the number of unordered unresolved pairs at each even order through length 13. Once zero is reached subsequent counts must stay zero.

## Lean replay

Read the included build policy in `docs/BUILDING.md` before any Lean build. Use a disposable extracted directory. The bounded helper discovers modules from its local Git index. The source-only archive contains no dependency cache or Git metadata. Provision the pinned toolchain and Mathlib cache under suitable aggregate protection. Keep the cache between invocations.

```bash
set -euo pipefail
git init -q
git add --intent-to-add TetraStereo
target=TetraStereo.Combinatorics.FourLawResults
python3 -B tools/build_lean_project_bounded.py --check --module "$target" > selected.plan
sed -n 's/^  \(TetraStereo\..*\)$/\1/p' selected.plan | diff -u evidence/modules.txt -
```

The selection must match all 294 local modules in the supplied list. Use the supplied wrapper only with Linux cgroup v2 and an available user systemd manager. The wrapper verifies both aggregate settings before invoking the command. If this protection cannot be established, do not build. The wrapper has a one-hour limit, so a cold replay may need repeated focused invocations. No umbrella build or executable target is required.

```bash
set -euo pipefail
bash tools/under_scope.sh python3 -B tools/build_lean_project_bounded.py \
  --module TetraStereo.Combinatorics.FourLawResults
mapfile -t modules < <(grep '^TetraStereo\.Combinatorics\.FourLaw' evidence/modules.txt)
test "${#modules[@]}" -eq 15
bash tools/under_scope.sh lake env leanchecker -v "${modules[@]}"
```

The manuscript was typeset with Tectonic 0.17.0 and the DejaVu Sans Mono system font. The PDF can be read independently of the proof toolchain.
