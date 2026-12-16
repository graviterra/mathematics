# Verifying the bound on L(5)

[Statement and argument](README.md) · [Plan](lean/plan.log) · [Six additions](evidence/additions.txt) · [Kernel replay](evidence/kernel.log)

The [source archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/lattice-2026-12-16/reproduction.zip) includes all 405 project modules in the dependency closure, toolchain and dependency pins, licences, replay tools and logs. The repository shows the six additions and the evidence. Use the archive for replay. It omits the compiled cache.

The focused builds ran in a development project with 718 available modules and a matching dependency cache. Each request selected only its named target and dependencies. The final target selected 405. The isolated plan includes exactly those 405 modules, with an ordering computed for the smaller project. Before kernel replay, the source and build fingerprints were compared with the corresponding artifacts. The kernel checked all 405 project modules in the isolated directory. This was a replay of built objects, with a separate plan check on the packaged sources.

| Step | Focused build record |
| --- | --- |
| Localization of moment relations | [Local](evidence/Local.log) |
| Separation in a flat | [Flat](evidence/Flat.log) |
| Rank of a support | [Rank](evidence/Rank.log) |
| Normalization and maximal supports | [Peak](evidence/Peak.log) |
| Inserting a point | [Insert](evidence/Insert.log) |
| Upper and lower bounds | [Bound](evidence/Bound.log) |

The endpoint `Zakharov.Lattice.interval` permits only the standard Lean principles `propext`, `Classical.choice` and `Quot.sound`. The upper bound has no hypotheses about the classification of faces or any unverified preprint.

## Replay from the extracted directory

Use Linux with a working user systemd manager, cgroup memory controls, Bash, Git, Python 3.11 or newer and the pinned Lean toolchain. Set `CACHE_ROOT` to a project with matching toolchain, Lake files and compiled Mathlib dependencies. Start with the checksum and plan checks.

```bash
sha256sum -c SHA256SUMS
bash lean/replay.sh "$CACHE_ROOT"
```

After inspecting the plan, the following commands request the single endpoint in a fresh directory with a 4 GiB aggregate cap. The kernel replay has a separate 5 GiB cap. Both disable swap within their scopes.

```bash
set -euo pipefail
log=$(mktemp)
bash lean/replay.sh "$CACHE_ROOT" --run | tee "$log"
project=$(sed -n '1s/^Isolated directory //p' "$log")
bash lean/recheck.sh "$project"
```
