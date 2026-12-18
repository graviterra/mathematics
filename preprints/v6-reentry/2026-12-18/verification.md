# Checking the six-spin phase diagram

[Manuscript](manuscript.pdf) · [Projection checks](verification/fixed-m.txt) · [Spin-sector calculations](verification/replay.txt) · [Build records](verification/focused-build.txt)

## Formal scope

The [entry file](TetraStereo/Combinatorics/UniversalMolResonancePhaseResults.lean) checks 36 named results. Its audit permits the standard Lean principles `propext`, `Classical.choice` and `Quot.sound`. The statements refer to a specified finite Hamiltonian. Source transcription, literature comparisons and analytic continuation of the perturbation series are separate written arguments. Numerical graphs are illustrations.

The [46 target hashes](verification/checked-targets.sha256) match successful bounded development builds. The final check used cached dependencies. The package manager reported local changes in dependency checkouts. The [public plan](verification/plan.txt) selects the same 250 modules, including 204 supporting modules. Eight public support files in OneCenter differ from the development versions in comments. Comparison after removing comments and normalizing whitespace found no code difference. A fresh build of the distributed snapshot from clean dependencies has not been performed.

## Verify the download

Unpack the [ZIP](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/v6-reentry/2026-12-18/reproduction.zip) in its own empty directory, enter `six-spin-reentry` and run the following. SHA256SUMS covers all distributed files except the manifest and archive themselves.

```sh
sha256sum -c SHA256SUMS
sha256sum -c verification/checked-targets.sha256
python3 -B validation/check_v6_reentry_multiplicity.py
python3 -B validation/check_v6_ground_phases.py --polynomials --point 1 0.5 0.3 1.55
```

The first replay needs SymPy. The second also needs NumPy. Compare with the two text outputs linked above. The optional point calculation uses floating point. To regenerate both plots add `--svg field.svg --zero-svg zero.svg` to the second call. The two figure PDFs are supplied beside the TeX file. Run `tectonic manuscript.tex` for a new typesetting. The [experiment](https://www.graviterra.org/v6-reentry) is included as an HTML fragment.

## Inspect the Lean selection

Use a standalone extracted copy. The helper enumerates sources from Git. Only initialize a new index in that copy. In a Stereolib clone skip the first two commands and work at its repository root.

```sh
git init -q
git add -N -- TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalMolResonancePhaseResults
```

The plan check requires Python and Git. It does not invoke Lean. The total repository size varies by distribution. The selected set should match [the 250 entries](verification/plan.txt). For elaboration use Lean 4.28.0 and the pinned Mathlib checkout, with the cache populated. Run the helper with the same module and omit `--check` only inside a verified aggregate memory limit covering Lake, Lean, compilers and all descendants. The development run used a cgroup with a 4 GiB limit and zero swap. If no such limit can be enforced, stop at the plan check. Do not start a whole-project build.

## Credit

The preprint and figures are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The included code is under [Apache 2.0](LICENSE-code). Cite Graviterra, *When the singlet returns in a six-spin magnet*, research preprint, 18 December 2026. The [precedent review](reentry-precedent.md) and [multiplicity comparison](multiplicity-precedent.md) credit earlier work.
