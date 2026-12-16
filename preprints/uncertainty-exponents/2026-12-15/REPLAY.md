# Verify the 7-module proof

Use an extracted copy of this directory, Linux with systemd user scopes and cgroup v2, Bash, Git, Python 3.11+, Lean 4.28.0 and a trusted, prepared Stereolib package cache with the same toolchain, manifest and Lake file. Run from the directory containing this file. Set CACHE_ROOT to the prepared checkout's absolute path. The directory must be writable for temporary files.

```bash
sha256sum --check --quiet SHA256SUMS
bash lean/replay.sh "$CACHE_ROOT"
```

Compare the printed plan with [the recorded plan](lean/plan.log). The script checks the exact source inventory, including the target `TetraStereo.Combinatorics.LeapInverseClassification`. The following command repeats the plan check and starts in a fresh isolated project directory. It shares only the prepared package cache.

```bash
bash lean/replay.sh "$CACHE_ROOT" --run
```

Use the isolated directory printed by that second command as RUN_DIR. Run the kernel replay separately.

```bash
bash lean/recheck.sh "$RUN_DIR"
```

Both scripts enforce an aggregate 4 GiB memory limit with swap disabled and a 120-minute timeout for their main jobs. The [input guard](lean/tools/check_replay_inputs.py) compares source contents, dependency fingerprints and object presence. It trusts the local compiler and cache and does not authenticate compiled object bytes. The replay checks declarations with the toolchain's own kernel and compares the reported modules with the plan.

## Recorded evidence

The [focused compilation records](evidence/focused/) correspond to the new files. The [confirmation build](evidence/build.log) in a separate project reused local objects under a 5 GiB aggregate limit. The [kernel replay](evidence/kernel-replay.log) ran in a separate 4 GiB scope, matched all 7 modules and reported zero swap. These checks used cached dependencies. The commands above allow a rebuild without local project objects. The package checksum list excludes itself and the outer archive.
