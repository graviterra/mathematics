# Reproduction guide

The [main entry point](lean/TetraStereo/Combinatorics/LeapWitnessResults.lean) imports 371 project modules including itself. The [three-count proof](lean/TetraStereo/Combinatorics/LeapTrioResults.lean) and [four-count proof](lean/TetraStereo/Combinatorics/UniversalRecoverPooled.lean) concern the same error model.

## From an extracted reproduction archive

Use Python 3.10 or later and standard GNU tools. Start in the directory containing this file.

```bash
sha256sum --check --quiet SHA256SUMS
python3 -B pairs/verify.py
python3 -B pairs/feedback.py
python3 -B pairs/decode.py 12250 4206 4572
python3 -B pairs/decode.py 11682 4206 4572
python3 -B adaptive/verify.py
```

The fixed verifier evaluates [104 pairs](pairs/witnesses.json), reconstructing every launched probe via exact integer bit sets. It rules out all 22,155 pairs of fixed times and checks the decoder on the 208 inputs. [Expected output](evidence/two-ticks.log)

The feedback verifier checks [51 records](pairs/first.json). Each record specifies a first tick, a single first answer, and a list of witness pairs. All listed inputs must produce that first answer. Together their agreement sets must cover **every** possible second tick. A record also rules out any other first tick having that same answer throughout the record. [Expected output](evidence/feedback.log)

The [executable decoder](pairs/decode.py) implements necessary inequalities. It should return 5 and 7 on the two examples. It assumes valid data. It can accept an impossible report. The Lean [decoder](lean/TetraStereo/Combinatorics/LeapTrioResults.lean#L55) specifies unique compatibility noncomputably. The code in Python is separately tested.

The registered-site verifier and six input trees come from the TetraStereo prime-memory recovery package. It checks site bounds, distinctness along each path, depth, all 164 possible nonconstant blocks, and every reachable sequence with the allowed number of incorrect replies. [Expected output](evidence/adaptive-sites.log)

## Lean replay

Read [BUILDING.md](lean/docs/BUILDING.md). Use a prepared Stereolib checkout or matching cache root with the pinned Lean toolchain, Mathlib and dependency cache from the supplied Lake manifest. Set CACHE_ROOT to its absolute path. The cache root must allow isolated temporary directories. The scripts need a Linux user systemd manager with working memory and swap controls.

```bash
bash lean/replay.sh "$CACHE_ROOT"
```

Compare the printed module list with [plan.log](lean/plan.log) before running the build. The following invocation starts a fresh temporary project. It shares only the prepared dependency cache.

```bash
bash lean/replay.sh "$CACHE_ROOT" --run
```

Set RUN_DIR to the isolated directory printed by the second invocation. For the separate kernel pass run

```bash
bash lean/recheck.sh "$RUN_DIR"
```

Both distributed commands enforce a 6 GiB aggregate limit, zero swap and a 120-minute timeout for the main jobs. The [input checker](lean/tools/check_replay_inputs.py) verifies byte-for-byte sources, toolchain configuration, dependency fingerprints and artifact presence. The replay trusts the local compiler, kernel and package cache. It does not authenticate the compiled bytes independently.

## Evidence in this release

The [confirmation build](evidence/build.log) reused all 371 local project artifacts after focused bounded builds. That confirmation used a 5 GiB aggregate limit. The [kernel replay](evidence/kernel-replay.log) in a separate 6 GiB scope matched all 371 modules and reported a peak of 3,411,247,104 bytes with zero swap. The local control-group identifier in the confirmation log is redacted. The recorded confirmation was a cache-assisted run. The commands above support rebuilding from source without those project objects.

Checksums cover the package contents except the checksum list itself and the enclosing archive. The repository records the archive digest separately. The mathematical evidence is distinct from historical priority or independent peer review.
