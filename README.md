# Split Langevin dynamics and Brownian switching

**Michael J Reale and ChatGPT Astra** · Graviterra

[Launch paper](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/launch-transition.pdf) · [Switching paper](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/brownian-switching.pdf) · [Proof supplement](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/switch-proofs.pdf) · [Scope of the 37 results](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/claims.md)

This is the complete **243-module Lean 4.37.1 port** of the formal development published alongside both papers. Start with the [exact experiment](TetraStereo/Engine/RingRotorSplitExact.lean), the [noisy transition](TetraStereo/Engine/RingRotorSplitTransition.lean), the [Brownian switch construction](TetraStereo/Engine/RingRotorSplitSwitchBrownian.lean) or the [joint transform given the curve](TetraStereo/Engine/RingRotorSplitWienerProductCurve.lean). The papers also contain written arguments. In particular the full molecular response limit and the online stopping asymptotics require steps beyond these proofs.

## Statement comparisons

| Result | Compared declaration | Scope |
|---|---|---|
| [Conditional Poisson switches](https://github.com/graviterra/mathematics/tree/00d0723ab15a377b2357638524ff7b3eb59f90b5) | [`BrownianRange.switching`](https://github.com/graviterra/mathematics/blob/00d0723ab15a377b2357638524ff7b3eb59f90b5/Solution.lean) · [Report](https://github.com/graviterra/mathematics/blob/00d0723ab15a377b2357638524ff7b3eb59f90b5/verification/comparator.json) | For each positive starting range the law of the count conditional on the stopped past is Poisson. The chance of ending at the other extreme on doubling the range is 3/8. |
| [Information at two noise levels](https://github.com/graviterra/mathematics/tree/29d6c51202619f6414bad2bdac0e2164173da6e3) | [`LangevinScale.two_scale`](https://github.com/graviterra/mathematics/blob/29d6c51202619f6414bad2bdac0e2164173da6e3/Solution.lean) · [Report](https://github.com/graviterra/mathematics/blob/29d6c51202619f6414bad2bdac0e2164173da6e3/verification/comparator.json) | For bounded centered i.i.d. log ratios with positive variance, the two strict upper tails converge jointly to probabilities for one stopped Brownian path. Both full and growing finite records are covered. |
| [Optimal retrospective forecasts](https://github.com/graviterra/mathematics/tree/d79fbc72ac0f1611d9c66e0c99edb3e7dc8a6282) | [`BrownianPrediction.forecasts`](https://github.com/graviterra/mathematics/blob/d79fbc72ac0f1611d9c66e0c99edb3e7dc8a6282/Solution.lean) · [Report](https://github.com/graviterra/mathematics/blob/d79fbc72ac0f1611d9c66e0c99edb3e7dc8a6282/verification/comparator.json) | For zero drift and a fixed terminal range, the final side and ranked turns give the optimal estimates of three times. The finite-list theorem includes zero retained turns. |
| [Exact launch classification](https://github.com/graviterra/mathematics/tree/3fd22331f52902af64f7ac276a0110830846a96f) | [`ExactLaunch.classification`](https://github.com/graviterra/mathematics/blob/3fd22331f52902af64f7ac276a0110830846a96f/Solution.lean) · [Report](https://github.com/graviterra/mathematics/blob/3fd22331f52902af64f7ac276a0110830846a96f/verification/comparator.json) | One decoder recovers the visible coordinates simultaneously for all launches. Equivalence, singularity, measurable recovery and independent launch populations are covered. |
| [Number of readings](https://github.com/graviterra/mathematics/tree/3b23999ac42967d6eabb6de38953480430c5f9a9) | [`InverseReadings.sharp_count`](https://github.com/graviterra/mathematics/blob/3b23999ac42967d6eabb6de38953480430c5f9a9/Solution.lean) · [Report](https://github.com/graviterra/mathematics/blob/3b23999ac42967d6eabb6de38953480430c5f9a9/verification/comparator.json) | For a known length N, every panel of 2N−1 distinct positive variances identifies the recoverable parameters. The finite adaptive lower bound uses well-founded strategies. For infinite clocks, the rule need only terminate on realizable records. |

Each project supplies its own challenge and solution files. The five supporting source trees together use 145 distinct modules from this port. The extra theorem on policies that terminate on realizable infinite clocks is in the inverse project’s proof entry point. Local Comparator runs checked these five declarations against the separate statements and replayed them under Lean, NanoDa and con-ron. No registration status is implied.

## Checking the archive

The [final audit](TetraStereo/Engine/RingRotorSplitSwitchAudit.lean) inspects all 242 other modules. The four audit layers use explicit full imports so that Lean's module system exposes private and generated declarations to the checks. The audit rejects local axioms, missing full imports and theorem dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It identified **3,004 theorem entries**, including 693 hidden from public lookup. These counts include generated declarations and depend on the compiler. The [previous edition](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/verification.md) recorded 2,931 entries with Lean 4.28.0.

[Build plan](verification/build.plan) · [Audit output](verification/axioms.log) · [Kernel replay](verification/replay.log) · [Input hashes](verification/inputs.sha256)

The bounded build ran serially, resuming verified source fingerprints after fixes. We checked every final fingerprint and compiled artifact pair. Standalone Lean kernel replay covered all 243 modules in nine batches, including the audit itself. The replay list records the modules reported by each successful run. Dependencies outside this source tree used the pinned caches. These checks establish proof validity within the stated models and assumptions.

To reproduce, use this checkout and the helper from the [original reproduction archive](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/reproduction.zip). Keep that archive in a separate directory. Follow its `docs/BUILDING.md` for dependency provisioning and memory limits. Set `helper` to the absolute path to its `tools/build_lean_project_bounded.py`. Use this project's toolchain and manifest. Run from this checkout with the working tree at the recorded revision.

```bash
set -euo pipefail
sha256sum --check --quiet verification/inputs.sha256
plan=$(mktemp)
target=TetraStereo.Engine.RingRotorSplitSwitchAudit
python3 -B "$helper" --project-root . --check --module "$target" > "$plan"
diff -u verification/build.plan "$plan"
```

Run the remaining commands inside an enforced process-tree memory scope. We used 8 GiB with swap disabled. The helper and all descendants must be inside that scope. For each replay batch, supply precisely the module names in its block in `verification/replay.log`.

```bash
export LEAN_NUM_THREADS=1
python3 -B "$helper" --project-root . --module "$target"
for batch in $(awk '/^Batch / { print $2 }' verification/replay.log)
do
  mapfile -t modules < <(awk -v b="$batch" '/^Batch / { active = ($2 == b) } active && /^replaying / {print $2}' verification/replay.log)
  lake env leanchecker -v "${modules[@]}"
done
```

The original manuscripts describe the division of work. Michael J Reale directed the research. ChatGPT Astra and collaborating AI agents developed arguments, manuscripts and Lean proofs. Codex agents performed the migration and internal checks. These records do not claim independent human review.
