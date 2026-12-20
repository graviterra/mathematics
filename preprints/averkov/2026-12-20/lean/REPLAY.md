# Rebuilding the Lean proofs

**The maximum volume of maximal hollow lattice polytopes**

Michael Reale · Graviterra, California, USA · mreale@graviterra.org ·
Lean 4.28.0 reproduction package · 20 December 2026

The reference build used Linux x86-64 and Lean 4.28.0. The compiler, bundled Lean distribution and operating system are the starting point. There are no compiled proof objects in this archive. The instructions build the selected project and the required third-party Lean modules from sources. The standard library is supplied by the toolchain.

## Inspect first

Use a new directory outside an existing checkout. Extract only the proof package. A fresh extraction avoids any previous compiler output and leaves existing caches untouched. The helper uses Git's index to identify sources. The plan command initializes a disposable local index in the extracted directory. It performs no remote write.

Requirements include Git, Python 3.11 or later, Bash, standard GNU tools, Lean and Lake as specified in `lean-toolchain`, and Node.js with npm for the ProofWidgets frontend. Network access is needed to fetch nine pinned Git revisions and the npm dependencies. Review the scripts and their inputs before executing dependency code. Run on Linux with a delegating systemd user manager and cgroup v2 memory accounting.

```bash
sha256sum -c SHA256SUMS
bash replay.sh plan
```

Read the plan. It lists 140 local modules. The original theorem takes 113 of them. The readable restatement and sharp projection theorem together take 116 including those 113. There are 24 additional local modules outside these closures. The historical executable stanza in `lakefile.lean` has been retained. Only the named library modules belong to this check. No executable or umbrella target is needed.

## Run under a hard memory limit

Run this from the same directory after inspecting the plan.

```bash
set -o pipefail
systemd-run --user --scope --quiet \
  -p MemoryMax=18G -p MemorySwapMax=0 -p RuntimeMaxSec=21600 \
  bash replay.sh verify 2>&1 | tee ../averkov-reproduction.log
```

The verifier checks process-tree limits before any build and stops if they are unavailable. It fetches the revisions in [the manifest](lake-manifest.json) using [the revision list](verification/deps.txt), builds the JavaScript frontend of ProofWidgets, checks for pre-existing Lean libraries and invokes the bounded helper with explicit module names. Precompiled package downloads are disabled. A Git-tracked ProofWidgets lockfile trace is metadata for the JavaScript package lock. It contains no Lean proof.

Successful output includes a match for all 140 build fingerprints, a replay for each local module and a fresh-environment replay of `TetraStereo.HollowAverkov`. Inspect the types and axiom lists of `Hollow.averkov_conjecture_eight`, `AverkovLiteral.conjecture_eight` and `Hollow.sharp_projection`. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The `assert_kernel_only` command checks transitive axiom dependencies during elaboration. Lean's `leanchecker` reconstructs each file over its imports. Fresh mode replays the named file together with its imports from an empty environment. Both modes use the Lean kernel.

## Scope of the records

The recorded check first rebuilt the exact 137-module incoming archive. Three additional files were then compiled against those newly built inputs. The one-pass recipe here checks the same 140-file source set. It uses network Git fetches in place of local source clones. Compare source hashes, revisions, successful exits and axiom reports. Binary hashes are diagnostic and may vary by platform or build configuration.

Kernel replay leaves the interpretation, prose proof and priority to mathematical review. For a semantic audit, start at [HollowLiteral.lean](TetraStereo/HollowLiteral.lean) and compare its definitions with [Averkov, pp. 1, 2 and 10](https://arxiv.org/pdf/1803.04852#page=10).

## Supplementary check of the combined environment

The [standalone audit](tools/Audit.lean) loads the 140 built modules by their exact names after compilation. It rejects local axiom declarations and compares the type and value of each stored theorem with the resolved entry. It checks the named endpoints and the union of transitive axiom sets of all local theorem entries, including compiler-generated and private lemmas. It then calls the Lean 4.28 fresh replay routine once on the combined import environment, checks each theorem is still present and repeats the axiom check. See [LeanChecker](https://github.com/leanprover/lean4/blob/v4.28.0/src/lean/LeanChecker.lean) and [its replay implementation](https://github.com/leanprover/lean4/blob/v4.28.0/src/lean/LeanChecker/Replay.lean) for details. The replay routine skips unsafe and partial constants and can load axioms. This is why the axiom check matters.
