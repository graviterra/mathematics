# Verification record

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The three groups ran in separate isolated projects with Lean 4.28.0, the pinned Mathlib cache, the bounded helper and an independent `leanchecker` invocation for each module. Each project had an enforced 3 GiB aggregate cgroup limit covering the helper and descendants, with swap disabled. The driver checks the effective limits before compilation.

| Group | Modules replayed | Axiom reports | Peak bytes | Swap peak |
|---|---:|---:|---:|---:|
| Graph | 20 | 64 | 541,540,352 | 0 |
| Shapes | 7 | 39 | 538,226,688 | 0 |
| Probes | 6 | 31 | 576,167,936 | 0 |

Graph and Shapes share Fiber, FiberDual and ShapeCells. There are 30 distinct modules and 121 distinct axiom reports. Of those, 24 modules and 94 reports are new. The reused files are Fiber, FiberDual, PairPanel, PairNecessity, PairWords and PairDamage. The reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The source hashes in all three groups were checked against the checkout and the exported files. The kernel checks cover Lean declarations. Human-readable proofs and historical comparisons are explanatory material.

## Inspect the export

From the unzipped `quantitative-extensions` folder, run the following integrity checks.

```bash
sha256sum --check MANIFEST.sha256
sha256sum --check evidence/*.sources.sha256
```

The evidence directory contains a plan, digest list and replay log for each group, plus the deduplicated axiom reports in `axioms.txt`. The package does not include binary libraries or a copy of the workstation cache.

## Fresh replay

Use a prepared TetraStereo checkout with matching pins, cached package imports, the bounded helper, a Linux user systemd manager and a delegated memory controller. Read the checkout's `docs/BUILDING.md` first. From the export directory set `root` to the absolute path of that checkout. Pick one group and inspect the exact plan before building.

```bash
group=Graph
mapfile -t modules < <(sed -n 's/^  TetraStereo\.Replication\.//p' "evidence/$group.plan.log")
bash replay.sh "$root" "${modules[@]}"
```

After inspecting that plan, use the same selection for the bounded build and kernel replay.

```bash
bash replay.sh "$root" --run "${modules[@]}"
```

Repeat for `Shapes` and `Probes`. The driver uses a fresh project under the checkout's scratch directory. It verifies all selected source files, requires all local dependencies explicitly, checks the effective scope limits, runs the bounded helper and replays each selected module. It compares the final source snapshot and checks the axiom reports before declaring success.
