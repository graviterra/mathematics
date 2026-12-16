# Verification and reproduction

## Scope checked

Lean 4.28.0 and Mathlib v4.28.0 are pinned in this extraction. The proof entry point is [FourRiseSpectrum.lean](../lean/TetraStereo/Combinatorics/FourRiseSpectrum.lean). Its dependency selection contains 279 local modules, including 15 new FourRise modules and 264 dependencies from the earlier proof package. There are 73 theorem declarations in the additions, including auxiliary lemmas.

* [First focused build](evidence/FourRiseResults.log) and [final focused build](evidence/FourRiseSpectrum.log) used warnings as errors. Each addition was compiled by the bounded helper. The cumulative build logs also show accepted cache entries. The original proof workspace contained 294 modules, of which the final check selected 279.
* The compiled source digests for the additions are in [compiled.sha256](evidence/compiled.sha256). They were compared with the packaged files. Inherited Lean modules were compared with the previous four-site extraction.
* [First kernel replay](evidence/rise-replay.log) and [second kernel replay](evidence/spectrum-replay.log) cover all 15 additions with Lean's checker against their imports. Each successful log ends with the exit status recorded by its caller. The system-specific process scope paths were omitted.
* [FourRiseResults](../lean/TetraStereo/Combinatorics/FourRiseResults.lean) issues 22 kernel-authority checks and [FourRiseSpectrum](../lean/TetraStereo/Combinatorics/FourRiseSpectrum.lean) issues 10, with some repetition. The authority checker permits `propext`, `Classical.choice` and `Quot.sound`. Both entry points print the axiom dependencies of their headline results. The new proof modules contain no placeholder proofs, additional axioms or native decision procedures.
* The argument uses no numerical sampling or external assumption about the existence of special primes. The auxiliary [numerical example](COUNTS.md) uses independent computations to give particular counter values. The theorem establishing the first separating order is independent of those computations.

The builds and checker invocations ran in enforced memory scopes with a 5 GiB limit per process tree and swap disabled for each scope. This is focused proof verification. It does not establish the correctness of the entire parent repository, and the checker uses Lean's own kernel.

## Replay

Use a newly extracted copy in a disposable directory. This source-only archive includes neither Git metadata nor dependency caches. It requires Bash, Python 3, Git, the pinned Lean toolchain and the Mathlib dependencies specified by [lake-manifest.json](lake-manifest.json). Provision a compatible dependency cache separately under appropriate aggregate resource limits. Read the included build policy in `docs/BUILDING.md` first. Only the focused module commands below apply to this extraction.

The helper uses the Git index to discover modules. Only initialize Git in the newly extracted copy.

```sh
set -eu
sha256sum -c SHA256SUMS
sha256sum -c evidence/compiled.sha256
git init -q
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.FourRiseSpectrum
```

The resulting dependency selection should contain exactly 279 local modules. The supplied wrapper requires Linux cgroup v2 and a user systemd manager. It checks the effective aggregate memory limit and swap setting before running the command. If that protection cannot be established, do not build. Avoid an umbrella build. The wrapper has a one-hour limit per invocation, so a cold build may need multiple invocations. Retain the cache and progress ledger.

```bash
set -eu
bash tools/under_scope.sh python3 -B tools/build_lean_project_bounded.py \
  --module TetraStereo.Combinatorics.FourRiseSpectrum
mapfile -t modules < <(grep '^TetraStereo\.Combinatorics\.FourRise' evidence/modules.txt)
test "${#modules[@]}" -eq 15
bash tools/under_scope.sh lake env leanchecker -v "${modules[@]}"
```

The Lake configuration retains the parent project's executable declaration to preserve dependency fingerprints. The executable and unrelated modules are outside the selected proof.
