# Verification and replay

## What was checked

The formalization uses Lean 4.28.0 with Mathlib v4.28.0 pinned by [lake-manifest.json](lake-manifest.json). The package contains 265 local Lean modules. There are 39 additions named Four*.lean and 226 existing dependencies. In the author's working copy the inherited Lean files were compared byte for byte with the checkout. The mathematical entry points are [FourResults](../lean/TetraStereo/Combinatorics/FourResults.lean) and [FourFrontier](../lean/TetraStereo/Combinatorics/FourFrontier.lean).

| Check | Evidence |
| --- | --- |
| Core result and its 258-module dependency selection | [Build log](evidence/FourResults.log) |
| Extension including the order-six example and spacing theorem | [Build log](evidence/FourFrontier.log) |
| Executed integer counter and reference decoder | [Smoke log](evidence/FourSmoke.log) |
| Combined dependency closure | [Module list](evidence/modules.txt), [final bounded check](evidence/Full.log) |
| Separate Lean kernel replay of every addition | [First 33](evidence/four-replay.log), [additional six](evidence/frontier-replay.log) |
| Extra fresh-environment replay of the core theorem and its imports | [Fresh replay](evidence/fresh.log) |

Each build used the focused bounded helper with warnings treated as errors. Each build or checker process tree ran under an enforced 5 GiB memory limit with swap disabled for that scope. Scope paths are removed from the logs. Successful checker logs end with a status line added by the caller after checking the process exit status. The 279-module laboratory inventory included 14 modules outside the final selection. The supplied package includes exactly the selected 265. Progress logs include cache hits. No umbrella build was attempted.

[FourResults](../lean/TetraStereo/Combinatorics/FourResults.lean) has 58 `assert_kernel_only` checks. [FourFrontier](../lean/TetraStereo/Combinatorics/FourFrontier.lean) adds seven at its entry point. The [authority check](../lean/TetraStereo/KernelOnly.lean) allows only `propext`, `Classical.choice` and `Quot.sound`. The exact witness counts 52 and 68 are checked with `decide +kernel`. No proof in the additions uses `sorry`, `admit`, custom axioms or `native_decide`. The smoke module uses separate evaluation commands. Kernel replay uses Lean's own kernel. It does not supply external mathematical review.

[FourSmoke](../lean/TetraStereo/Combinatorics/FourSmoke.lean) runs two six-site examples with candidate set {2,3} and error budget one. Each starts with a single positive residue per block. The first six tests invert one site each. The seventh leaves the word unchanged. All fourteen answers equal the supplied labels.

## Reproducing the checks

Work from a newly extracted copy of the archive. Only initialize Git in that disposable copy. The bounded helper uses the Git index to inventory Lean files. The archive contains neither build caches nor a Git database.

You need Python 3, Git, the pinned Lean toolchain, the Mathlib packages at the manifest revisions, and a Linux user manager with cgroup v2 memory enforcement. Read the included build policy in `docs/BUILDING.md` before a build. The source tree is a focused extraction, so unrelated project targets and full-tree validation examples in that policy do not apply. Avoid an umbrella build. Use a pre-provisioned compatible dependency cache or prepare the pinned dependencies separately within an enforced aggregate limit.

From the extracted directory, check integrity, register the source inventory and inspect the plan.

```sh
set -eu
sha256sum -c SHA256SUMS
git init -q
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.FourFrontier \
  --module TetraStereo.Combinatorics.FourSmoke
```

The plan should select 265 modules. The supplied scope wrapper checks its effective memory and swap settings before running the requested command. It sets a one-hour limit per invocation. A cold build may need more than one invocation. Preserve the local cache and progress ledger. If the aggregate memory limit cannot be enforced, do not build.

```sh
bash tools/under_scope.sh python3 -B tools/build_lean_project_bounded.py \
  --module TetraStereo.Combinatorics.FourFrontier \
  --module TetraStereo.Combinatorics.FourSmoke
```

After a successful build, run the checker. These are Bash commands. The first replays the new modules against their imports. The second replays the core and its imports in a fresh environment. Both can take several minutes.

```bash
set -eu
mapfile -t modules < <(grep '^TetraStereo\.Combinatorics\.Four' evidence/modules.txt)
test "${#modules[@]}" -eq 39
bash tools/under_scope.sh lake env leanchecker -v "${modules[@]}"
bash tools/under_scope.sh lake env leanchecker --fresh -v TetraStereo.Combinatorics.FourResults
```

The package includes the original toolchain and Lake configuration to preserve dependency fingerprints. The certificate-export executable named in the configuration belongs to the parent project and is outside the selection.
