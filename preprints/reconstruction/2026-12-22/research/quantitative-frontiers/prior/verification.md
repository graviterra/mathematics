# Verification and scope

**Graviterra** · Quantitative convex geometry

The 23 files in [TetraStereo/Replication](TetraStereo/Replication) are the proof sources from the earlier package. Together they use Lean 4.28.0 with the project's pinned Mathlib. Each verification group ran in an isolated scratch project with only its own local sources. The plan selected named modules with `tools/build_lean_project_bounded.py --check`. The build helper, all descendants and `leanchecker` ran under a verified 3 GiB cgroup limit with swap disabled. The project-wide build was never invoked.

| Group | Modules in run | Recorded memory peak in bytes | Swap peak |
|---|---:|---:|---:|
| Pair | 5 | 476831744 | 0 |
| Auxiliary | 6 | 488370176 | 0 |
| Fiber | 4 | 582717440 | 0 |
| Combined | 10 | 646742016 | 0 |

The combined proof imports `Fiber` and `FiberDual` again with identical source hashes. Its other eight files are the seven margin modules and `JointCertificate`. The distinct endpoint inspections break down as follows.

| Namespace | Axiom reports |
|---|---:|
| `Replication.PairPanel` | 18 |
| `Replication.Auxiliary` | 17 |
| `Replication.Fiber` | 23 |
| `Replication.Margin` | 22 |
| `Replication.Joint` | 5 |

Independent kernel replay here means Lean's separate `leanchecker` process rechecked each named compiled module. It does not mean a second formalization or an independent human review. The inspected declarations use only `propext`, `Classical.choice` and `Quot.sound`. Mathlib and the Lean installation are prerequisites. No conclusion about the rest of the repository follows from these runs.

## Evidence and reproduction

The export `output/quantitative-convexity.zip` contains the notes, proof sources, replay driver, pinned configuration, SHA-256 manifest and an `evidence` directory. For each group the files `*.plan.log`, `*.sources.sha256` and `*.replay.log` give the checked plan, source identities, builds, axiom reports, kernel replay lines and memory readings. `axioms.txt` collects the distinct reports. This companion copy uses local links and Graviterra headings. Its manifest covers this copy, with original proof sources and replay logs. Run the following from the `prior` directory.

```sh
sha256sum --check MANIFEST.sha256
sha256sum --check evidence/*.sources.sha256
```

For fresh elaboration use a prepared TetraStereo checkout with the bounded helper, matching pins, cached package imports and a Linux user systemd manager with a delegated memory controller. Read the checkout's `docs/BUILDING.md` first. From the export, set `root` to the absolute path of that checkout. Select one group and inspect the plan. For example, this selects the fixed-panel proof.

```bash
group=Pair
mapfile -t modules < <(sed -n 's/^  TetraStereo\.Replication\.//p' "evidence/$group.plan.log")
bash replay.sh "$root" "${modules[@]}"
```

After verifying the plan for the chosen group, request the matching build and kernel replay.

```bash
bash replay.sh "$root" --run "${modules[@]}"
```

Repeat with `Auxiliary`, `Fiber` and `Combined` for the other groups. The driver is the earlier independent composition replay driver. It uses the prepared checkout only for the helper, pins, cache and scratch directory. It checks the aggregate limit before compilation and rejects missing dependencies. The archive omits compiled libraries and the checkout's tools. The historical notes mentioned in the research discussion remain in the separate independent composition collection.
