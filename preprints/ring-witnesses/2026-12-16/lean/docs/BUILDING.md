# Safe development and verification

Updated **2026-10-16**. The [research release plan](RESEARCH_RELEASE_PLAN.md) separates static
snapshot preparation from proof replay, corpus reproduction and future stable-release certification.

The theorem corpus has a large Mathlib dependency graph. A named module or `lake exe` invocation
can still schedule thousands of jobs. The previous unrestricted executable build reached 20 Lean
processes holding 50.2 GiB and caused a workstation memory failure. A timeout does not prevent this.

## Static checks first

These commands do not start Lean:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 tools/repository_index.py --check
PYTHONDONTWRITEBYTECODE=1 python3 tools/test_repository_index.py
PYTHONDONTWRITEBYTECODE=1 python3 tools/test_generators.py
PYTHONDONTWRITEBYTECODE=1 python3 validation/test_score.py
sh validation/test-ledger-gate.sh
sh validation/ledger-gate.sh
python3 tools/build_lean_project_bounded.py --check
```

Choose tests from [the validation catalog](../validation/INDEX.md). The full Python test collection
includes Lean subprocess tests and substantial source-review replay; it is not a lightweight check.
The external CIP corpus gate is also a long computation.

## Large builds require two controls

Use the existing bounded helper **and** an enforced memory limit for the entire build process tree.
The helper serializes local modules and sets Lean threads to one. It does not impose a memory limit,
and initial dependency builds can still create additional processes.

On a Linux host with a working user systemd manager and cgroup memory controller, this example
limits the entire scope to 8 GiB and disables swap consumption:

```sh
python3 tools/build_lean_project_bounded.py --check \
  --through-module TetraStereo.Examples.V01ClaimPackage

systemd-run --user --scope \
  --property=MemoryMax=8G \
  --property=MemorySwapMax=0 \
  python3 tools/build_lean_project_bounded.py \
    --through-module TetraStereo.Examples.V01ClaimPackage
```

8 GiB is a conservative example, not permission to consume all available RAM. Choose a limit that
leaves sufficient headroom for the operating system and other work. Confirm the scope's effective
`MemoryMax` and memory-controller support on the actual host before accepting it as enforcement.
An already constrained container or batch job can provide the same aggregate protection.

If the memory controller or user manager is unavailable, do not fall back to an unrestricted build.
A per-process address-space limit is insufficient: multiple Lean processes can each stay below
that limit while exhausting the machine together.

The helper's `--through-module` selects an inclusive topological **prefix**, not only that module's
minimal dependency closure. Inspect the plan first. Preserve `.lake/` and the helper's progress
ledger so subsequent checkpoints reuse accepted work.

For focused proof work, repeat `--module` to select the exact local dependency closure in
topological order. Its `--check` output lists every selected module:

```sh
python3 tools/build_lean_project_bounded.py --check \
  --module TetraStereo.OneCenter.ProductionCIPOccurrenceDescriptorComparatorLaws
```

The same aggregate memory protection is required when executing this plan. The selection does
not cap external Lake dependencies. This workstation's systemd rejects `MemoryOOMGroup`; verified
`MemoryMax` and `MemorySwapMax` enforce the scope limit without that optional property.

## Claim-driven focused verification

The [claim workflow](claims/README.md) declares the required endpoints and applies the same
aggregate protection. Its module recipe uses the helper's opt-in `--artifact-ledger` and
`--artifact-evidence` mode. An existing compiled file is insufficient for a new authenticated
cache entry: the helper elaborates the pinned source with the pinned Lean executable, explicit
import artifacts and a fresh output location. Successful outputs replace the local cache only
after the previous bytes have been preserved in that attempt. Reuse requires the matching source,
context, controls, toolchain, artifact hashes and retained elaboration evidence.

This mode rejects unsupported setup options and missing import artifacts; it does not start an
implicit external dependency build. Keep both the cache and its prior evidence. The workflow's
writer and emitted-file checks also run under the aggregate cap and share the artifact lock with
the helper. A separate check imports the freshly compiled emitted file and executes the registered
kernel-only assertion. Follow the catalog's prerequisites and inspect a fresh plan before running.

Claim commands also have finite time budgets. For a module stage with exactly `N` planned local
modules, the serial helper receives `min(7200, max(900, 15 × N))` seconds. Its individual Lean
invocations still receive 900 seconds each. Preflight `--check`, writer, emitted-file compilation
and independent assertion commands retain 900 seconds. The shared recipe determines the actual
subprocess budgets and the receipt's exact `command_timeouts_seconds`; receipt validation
recomputes that list and the maximum `timeout_seconds` from the frozen stage.

The subprocess deadline excludes source snapshots and receipt reconciliation before and after
commands. Budget that work separately: for the current claim graph, add 14,400 seconds (four
hours) for validation and snapshots, plus 1,800 seconds of finalization margin, to the sum of
planned command budgets. Set this total as the scope `RuntimeMaxSec`, with
`TimeoutStopSec=15s`. This is 18,000 seconds (five hours) for a writer stage, 18,900 for an
emitted-file stage, and 23,490 for a 426-module stage. Observed prerequisite validation alone
took 60–70 minutes; the former 1,800-second allowance caused a writer's one-hour scope to expire
before execution. Reassess the separate validation allowance as the receipt graph grows. The
[claim workflow example](claims/README.md#inspect-and-execute) shows the scope properties.
Verify effective time and memory limits on the host. Neither a longer finite helper deadline nor
prewarming changes the memory cap, serial policy, source checks or proof obligations.

Keep failed attempts and completed artifact evidence after a timeout. A control-policy change
requires a fresh plan and technical revalidation; never rewrite earlier receipts to accept the
new policy or remove the cache as routine preparation. Record an external scope-deadline change
in a successor execution policy and prepare a fresh plan. If only this scheduling allowance
changes, pinned command controls and implementation identities remain unchanged; existing
receipts must still pass maintained freshness validation. Size an unattended queue's parent
deadline to cover the sum of all child deadlines, stop allowances and orchestration margin.

Receipts bind their original checkout and cache. After local integration into another checkout,
source-equivalent evidence verification can confirm matching sources while requiring the preserved
original workspace. It does not establish that the second checkout's compiled cache is ready.

## Executables and certificate verification

Commands in the CLI guide assume an executable and dependencies built from the intended source
revision. A binary's presence alone does not establish freshness. `lake exe tetrastereo_cert ...`
may rebuild it; do not launch that command outside the required memory protection when rebuilding
could be large. Generated certificate checks can also load substantial theorem dependencies.

Do not run a local umbrella build. Release certification and the standalone kernel-checker sweep
belong on a suitably provisioned, explicitly memory-constrained runner. Active research-snapshot CI
performs static preflight only. The earlier full CI configuration is preserved as
[nonexecuting historical data](release/legacy-final-ci.yml); a replacement full-certification
workflow remains to be prepared and verified. Cleanup/static checks do not replace those release
checks or independently reproduce the chemistry benchmark.

## Release hygiene

The whitespace gate checks maintained source and documentation while preserving exact bytes under
`docs/normative-review/runs/`, `source-evidence/` and `work/`. These are immutable review and source
artifacts; native HTML whitespace and Markdown hard breaks must not be rewritten to satisfy style.
The same byte-preservation rule applies to `source-snapshot/` and `failed-source/` trees within
`docs/universal-proof/validation/`. These hash-bound proof inputs are excluded from the committed
whitespace scan; authored reports, manifests and live Lean sources remain checked.
Preserved proof patches, diffs, validation logs and downloaded human-review sources also retain
their original bytes. Their hashes and package manifests provide integrity checks.
The sealed October 8 runtime-integration capture additionally retains four exact historical
inputs with native whitespace: the original working diff, downloaded Daylight HTML and two
predecessor Rule 4b proof files. CI excludes only those four identified paths; their packet
manifest verifies their bytes. Live Lean sources and current authored reports remain checked.
Authored normative-review documentation and exporters remain checked. Package manifests and review
validators establish artifact integrity separately.

For unpublished research-snapshot metadata, run:

```sh
sh validation/test-release-metadata-gate.sh
python3 -B validation/test_release_snapshot_gate.py
sh validation/release-metadata-gate.sh --snapshot
```

Snapshot preflight checks publication metadata and scope consistency. It does not approve
publication, certify the Lean corpus, or establish that a selective public export reproduces
private-checkout evidence. Complete the export and rights/privacy work in the
[release plan](RESEARCH_RELEASE_PLAN.md).

The default candidate mode and `--final` retain the stricter stable-release requirements.
`--final` additionally requires a clean committed tree and is expected to reject the unpublished
research tree. A future stable release must satisfy its full certification gates separately.
