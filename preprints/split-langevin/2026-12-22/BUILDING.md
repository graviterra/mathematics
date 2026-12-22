# Focused build of the two split Langevin papers

Use a separate extraction of the reproduction ZIP. Verify the checksums before generating files. The [replay guide](verification.md#repeat-the-focused-kernel-check) gives the commands for the 243-module plan, compilation and kernel replay.

Use the pinned Lean and Mathlib versions. Dependencies and compiled objects are external to the archive. The project has one entry point for verification, `TetraStereo.Engine.RingRotorSplitSwitchAudit`. Initialize a Git index in the new extraction and include all local Lean sources. Compare the output of the bounded helper in `--check` mode with the archived plan before any build.

Enforce an aggregate memory limit over the helper, Lake, Lean, compilers, linkers and every descendant throughout dependency setup and compilation. The recorded builds used a 6 GiB cgroup limit with zero swap. If the process tree cannot be constrained, stop after static checks. One thread, an individual process limit or a timeout does not bound aggregate memory. Avoid umbrella builds and preserve the dependency cache.

This snapshot includes the helper modules for focused `--check` and `--module` use. Optional project-wide artifact ledger and evidence modes require additional software and are outside this archive.
