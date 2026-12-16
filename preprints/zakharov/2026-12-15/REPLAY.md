# Replaying the dimension-five theorem

Run the commands from the extracted package root. The inputs are included. The Lean run also requires a prepared Stereolib checkout with the matching Lean 4.28.0 toolchain and Mathlib package cache, Linux cgroup v2 with user systemd scopes, Python 3.11+, Git and Bash.

## Check file integrity

```bash
sha256sum --check --quiet SHA256SUMS
```

The manifest covers the files in this package except itself. The outer ZIP has a separate checksum.

## Lean

Set `CACHE_ROOT` to the root of the prepared checkout. Check the plan first.

```bash
bash lean/replay.sh "$CACHE_ROOT"
bash lean/replay.sh "$CACHE_ROOT" --run
```

The replay script creates an isolated directory under the checkout's `tmp/`, links the existing package cache, and copies just the listed project sources. It compares toolchain and dependency pins, checks the dependency closure for each target and requires that their union equals the source inventory. The second command repeats the plan before it runs the bounded helper. The run is serialized in a single systemd scope with 4 GiB of memory, no swap and a 120-minute timeout. The scope covers the helper and all build descendants. Missing prerequisites cause the replay to stop.

The sole target is `TetraStereo.Combinatorics.FiveStable`. The [plan](lean/plan.log) contains its exact transitive closure. No umbrella build or executable target is involved. A kernel-only assertion checks the transitive dependencies of a named declaration for unapproved axioms. It does not discharge the hypotheses in its type.

The included logs record a staged replay in an isolated checkout and a copy of that checkout. The first stage began with no project object files. In stages 1–6 each extension compared existing inputs byte for byte. Stage 7 applied the [seven-file change](evidence/nine-sites.patch) limiting the classification premise to arrays with at least nine distinct sites. Its eleven focused checks used the same checkout and invalidated the affected dependencies. The first attempt at stage 8 exposed a name collision. After qualifying the slice predicates, we replayed all 14 additions in a copy with the first 307 project modules available and the new build products excluded. Stage 9 used that copy to verify the 46-label bound. Every stage used the bounded helper inside a checked 4 GiB scope with swap disabled.

| Target | Plan | Build log |
|---|---|---|
| FiveFrontier | [103 modules](evidence/first-plan.log) | [Stage 1](evidence/lean.log) |
| FivePlanar | [116 modules](evidence/second-plan.log) | [Stage 2](evidence/lean-planar.log) |
| FiveCharts | [153 modules](evidence/third-plan.log) | [Stage 3](evidence/lean-charts.log) |
| FiveSpatial | [157 modules](evidence/fourth-plan.log) | [Stage 4](evidence/lean-spatial.log) |
| FiveTetra | [191 modules](evidence/fifth-plan.log) | [Stage 5](evidence/lean-tetra.log) |
| FiveReduction | [263 modules](evidence/sixth-plan.log) | [Stage 6](evidence/lean-reduction.log) |
| FiveFinite | [307 modules](evidence/seventh-plan.log) | [Stage 7](evidence/lean-finite.log) |
| FivePoints | [321 modules](evidence/eighth-plan.log) | [Stage 8](evidence/lean-points.log) |
| FiveRange | [322 modules](evidence/ninth-plan.log) | [Stage 9](evidence/lean-range.log) |

The single command above checks the final sources directly. Historical stages document the development checks. Do not apply the historical patch to the final package. The final closure contains 860 `assert_kernel_only` commands, including four in the [concluding module](lean/TetraStereo/Combinatorics/FiveStable.lean). Earlier, looser bounds such as 10,633 labels remain as separate checked lemmas.

### How to read the verification records

The [first integration](evidence/lean-five.log) selected 470 of 471 available local modules. A temporary lookup experiment was outside the dependency closure. Only the 470 dependencies are in this package. The [stage plans and logs](evidence/checks.zip) record 146 successful focused runs. Intermediate plans may include a different total number of available files as the proof grew.

For the [confirmation run](evidence/lean-confirm.log) we used the packaged sources in an isolated checkout with the exact [470-module plan](lean/plan.log). We populated its cache with 460 previously checked modules. The bounded helper compared source and import fingerprints and rebuilt nine supporting modules and the final theorem. The run used a 2 GiB scope with swap disabled. Together the stage and confirmation logs record a successful compilation for each of the 148 additions since `FiveRange`. These staged checks reused earlier Lean outputs. The `--run` command above starts without local project objects.

### Kernel replay after compilation

The build prints the axioms used by `Zakharov.conjecture_1_6_five`. To check the compiled declarations again, set `RUN_DIR` to the isolated directory printed by the successful `--run` command.

```bash
bash lean/recheck.sh "$RUN_DIR"
```

The [guard](lean/tools/check_replay_inputs.py) compares the local source files, build configuration and dependency fingerprints against the package and checks that the compiled objects are present. It does not authenticate object contents. The [replay](lean/recheck.sh) requires exactly the project module inventory in the plan, supplies those objects to the toolchain’s `leanchecker` in a 4 GiB scope with swap disabled and compares the reported names with the plan. This uses the Lean kernel again. It is independent of the Python generators and uses the same kernel implementation as the build.

The [recorded kernel replay](evidence/kernel-replay.log) matched all 470 names in the original isolated theorem checkout, with a peak of 4,144,582,656 bytes and zero swap. The [source and fingerprint guard](evidence/inputs.log) also passed on the confirmation checkout. These checks ran separately during preparation. The distributed replay script runs the guard before the kernel replay.

## Evidence generation

```bash
bash check-evidence.sh
bash check-evidence.sh --derive
```

Both commands check the digests of the archived study, verify the prepared face tables, and regenerate the exceptional graph, facet and solid-model Lean data. The longer command also derives the tables again from the study. See the [evidence log](evidence/derive-final.log), the [face proof guide](zakharov/LARGE_FACES.md) and the [subset verifier](zakharov/solid/SEARCH.md). These commands use Bash, Python’s standard library, unzip and coreutils. They do not invoke Lean.

The [cover proposals](zakharov/solid/dual.json) record the positive components of rational covers found using the archived `charts.covering_bound` at plane cap 21. Each list begins with a common multiplicity followed by triples giving integer weight, affine dimension and zero-based indices. [The generator](zakharov/solid/covers.py) recovers affine parameters. [Lean](lean/TetraStereo/Combinatorics/GeoFlatCover.lean) checks the coverage, price and effect on a family independently of the solver. Optimality is unnecessary.

The twelve point lists are regenerated from the archived `charts.MODELS`. The coordinates and numbering follow the study credited in its `Wu-Peng-LICENSE.txt`. For every proposed forbidden mask the [witness verifier](lean/TetraStereo/Combinatorics/GeoTenWitnessCheck.lean) checks the multiplicities, support and signed affine identity. A triple can be encoded by repeating a site. The proof does not assume the generators found every forbidden relation.

The generator check compares 123 Lean modules and the pyramid index. This includes 17 spatial dispatch files, 25 height-band files and three barycentric projection files alongside the preceding 78. Some finite constants are supplied directly in the Lean sources. The regeneration scripts cover selected data, while the Lean target checks every module in the proof. The [paired-mask data](zakharov/solid/pair_duals.json) are proposed certificates for 95 covers with a plane cost of 21. The generator converts them to integer tickets, reuses covers on smaller supports and emits the proof for each ordered pair. [Lean](lean/TetraStereo/Combinatorics/GeoPairCheck.lean) checks all resulting inequalities including the price change for larger plane costs. No trust in the proposal procedure is needed.

The [slice](zakharov/solid/write_slices.py), [planar](zakharov/solid/half_grid.py), [uniform triangle](zakharov/solid/GeoTinyMask.py) and [pointwise triangle](zakharov/solid/GeoPointMask.py) generators propose finite search trees or coordinate changes. The [filter guide](zakharov/solid/FILTER.md) records how the additional lift exclusions were generated.

Replay leaves its scratch directory available for inspection. The build and evidence scripts print their scratch paths.
