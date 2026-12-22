# Replay of the pruning and grid theorems

**Graviterra** · Quantitative reconstruction

These nine modules use Lean 4.28.0 and the pinned Mathlib. Each group ran in a fresh isolated project. The bounded helper, all builds and separate `leanchecker` processes shared a 3 GiB aggregate limit with swap disabled.

| Group | Modules | Axiom reports | Peak bytes | Swap peak |
|---|---:|---:|---:|---:|
| [Grid](evidence/Grid.replay.log) | 4 | 23 | 465702912 | 0 |
| [Pruning](evidence/Pruning.replay.log) | 5 | 10 | 542048256 | 0 |

The [33 reports](evidence/axioms.txt) use only `propext`, `Classical.choice` and `Quot.sound`. See the [Grid plan](evidence/Grid.plan.log) and [Pruning plan](evidence/Pruning.plan.log).

The [mathematical note](../SHELLING-COST.md) links the precise statements. The movable-coordinate construction, delay theorem, new margin results and measurement extensions are written arguments. The [earlier 23 modules](../prior/verification.md) have separate logs and scope.

Check the recorded source hashes from this directory.

```sh
sha256sum --check evidence/*.sources.sha256
```

For fresh elaboration use a prepared TetraStereo checkout with the bounded helper, matching pins, cached package imports and a Linux user systemd manager with a delegated memory controller. Read the checkout's `docs/BUILDING.md` first. From this lean directory, set `root` to the absolute path of that checkout. Select one group and inspect the plan. For example, this selects the rational grid proof.

```bash
group=Grid
mapfile -t modules < <(sed -n 's/^  TetraStereo\.Replication\.//p' "evidence/$group.plan.log")
bash replay.sh "$root" "${modules[@]}"
```

After verifying the plan for the chosen group, request the matching build and kernel replay.

```bash
bash replay.sh "$root" --run "${modules[@]}"
```

Repeat with `Pruning` for the other group. The driver is the earlier independent composition replay driver. It uses the prepared checkout only for the helper, pins, cache and scratch directory. It checks the aggregate limit before compilation and rejects missing dependencies. The archive omits compiled libraries and the checkout's tools. The historical notes mentioned in the research discussion remain in the separate independent composition collection.
