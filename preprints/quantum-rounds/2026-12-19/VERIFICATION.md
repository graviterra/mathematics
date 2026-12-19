# Checking the two-versus-three-round separation

**Michael Reale, Ph.D. · Graviterra**

Lean 4.28.0 with the Mathlib revision in `lake-manifest.json`. Source code is licensed under Apache 2.0. Research direction and maintenance by Michael Reale. ChatGPT Astra performed the original mathematical search and formalization. Codex assembled the focused theorem, formalized the certification consequence and checked the printed polynomial identities.

## Start with the statement

Read [QuantumRoundSeparation.lean](QuantumRoundSeparation.lean). The structure `TetraStereo.Clar.Hidden.Paper.Separation` uses a single ordered pair of normalized orthogonal real singlets throughout. It binds the single-copy total variation bound, the two conditional expected costs and the cap, and a three-round projective decision rule. The absolute constant comes from a compactness argument. It is not a measured rate for a device.
The downloadable archive contains the exact source bytes used for the build. The online listing drops a final blank line.

| Paper | Declaration in the Paper namespace |
| --- | --- |
| Explicit states in a given layout | `explicit_pair` |
| Theorem 1, same pair with both bounds | `separation` |
| Corollary 2, acceptance of the target and rejection of the rival | `certification` |
| Corollary 3, connected solid family | `connected_patches` |
| Four integer identities in the three-site table | `certificates` |

The certifier conclusion concerns any protocol meeting the two stated inequalities. The upper bound uses knowledge of the particular rival. Trials use fresh copies and finite decision trees. The local bases in the three-round construction depend only on earlier layers.

## Proof map

The following module suffixes have prefix `TetraStereo.Combinatorics.UniversalMolClar`. The module list gives the full exact names.

| Argument | Where to inspect |
| --- | --- |
| Sign pair, membership, orthogonality and packing | HiddenStates, HiddenOrthogonal, HiddenArrange, Budget |
| Connected family and Clar number | TorusGraph, TorusConnected, TorusClar, HiddenTripleUpper |
| Six-site contraction and Born weights | AffinityBatchResponse, AffinityBatchLab, AffinityBatchUnit |
| Pinned planes, pair and triple exclusions | AffinityBatchPlane, AffinityBatchPairChecks, AffinityBatchTripleChecks, AffinityBatchNoEqual |
| Uniform positive defect and branch affinity | AffinityBatchMinimum, AffinityBatchDeficit, AffinityBatchBound |
| Parallel batches, refinement and coarse sign bound | HiddenBatchEnvelope, HiddenBatchOverlap, HiddenBatchEffects, HiddenBatchRecord |
| Adaptive fresh-copy tree and both conditional expectations | HiddenBudget, HiddenBatchTests, HiddenBatchLower |
| Trace-zero bases, causal protocol and phase calculation | AffinityTripleTrace, AffinityTripleSplit, AffinityTripleFinish, AffinityTripleScheme, AffinityTriplePhase |
| Probability-weighted phase moments and decision | HiddenTripleSwing, HiddenTripleSignal, HiddenTripleBalance, HiddenTripleVisibility, HiddenTripleDecision, HiddenTripleUpper |

The lower bound on branch distinguishability uses rank-one refined labels. The upper bound on sign variation survives forgetting those labels. The formal proof uses a finite envelope over settings, induction on common mass and phase moments weighted by branch probability. This handles impossible histories and zero weights without dividing by zero. Mathematical correspondence with the physical model and the historical discussion require human judgment.

## Verification record

The 450 inherited project modules come from [the 18 December 2026 source snapshot](https://github.com/graviterra/mathematics/tree/5e1db69080b609241215581f1b8e5a8196c648fb/preprints/clar-readout/2026-12-18/lean). Their sources and transitive build fingerprints matched the bounded build ledger. One new terminal module was compiled with six kernel-only assertions. The selected 451 project modules together contain 1,077 such assertions. The allowed logical principles are `propext`, `Classical.choice` and `Quot.sound`.

We used the bounded helper to select only these modules from the larger development workspace. The helper log shows 450 cache hits. We then ran a separate Lean kernel replay over the exact 451 compiled project modules. The module names were compared as a set against the plan. Toolchain and Mathlib imports are dependencies. This was an incremental build with a project kernel replay, not a cold rebuild of dependencies. No compiled cache is distributed.

## Reproduce

Download [the source and replay archive](lean-replay.zip) and enter its extracted quantum-rounds directory.

Use a fresh directory, Git, Python 3.11 or later, and Lean managed by elan. Verify the checksum list, stage the project sources in a local Git index for the helper and inspect the exact selection before building.

```sh
sha256sum -c SHA256SUMS
git init -q
git add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check --module TetraStereo.Combinatorics.QuantumRoundSeparation
```

The plan must list 451 modules. Use a host with an enforced aggregate process-tree memory limit for Lake and all descendants. The commands below illustrate Linux user systemd scopes. Confirm that both memory settings are effective on the host before running a build. Prepare the pinned dependencies and their caches under the same resource controls. Preserve the progress file between runs.

```sh
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=1 python3 -B tools/build_lean_project_bounded.py --module TetraStereo.Combinatorics.QuantumRoundSeparation
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=1 lake env leanchecker -v TetraStereo
```

Compare the replayed module names with `evidence/modules.txt`. The included build and kernel logs omit the host-specific systemd invocation identifiers.
