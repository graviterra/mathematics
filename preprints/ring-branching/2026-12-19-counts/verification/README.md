# Verification of the failure and population results

The [six entry points](counts.targets) select [76 project modules](counts.modules). This edition includes all 76 sources and their [SHA-256 hashes](lean.sha256). The 64 shared modules match the [previous release](https://github.com/graviterra/mathematics/tree/f01fe79949260ff7f4afba940c929ff00b7cef8b/preprints/ring-branching/2026-12-19) byte for byte. Its replay already included those modules.

Lean 4.28.0 completed the focused selection with cached dependencies. The toolchain’s leanchecker separately replayed the [12 additions](kernel-replay.txt) from their compiled imports. Each run used a process-tree limit of 4 GiB with swap disabled. The [71 assertion checks](assertions.txt) use the [kernel authority command](../TetraStereo/KernelOnly.lean). No clean-cache build or independent implementation of the Lean kernel is claimed.

[Instructions](../docs/BUILDING.md) · [Research note](../README.md)
