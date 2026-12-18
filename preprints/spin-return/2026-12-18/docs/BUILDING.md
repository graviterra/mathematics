# Bounded verification

Use the included helper and a verified memory limit on the entire process tree. A single-thread setting cannot enforce a memory cap. Run the plan check first from an isolated extraction with its Git index prepared as described in the research note.

~~~sh
python3 -B tools/build_lean_project_bounded.py --check --module TetraStereo.Combinatorics.UniversalSpinSeam
~~~

Verify that the selection consists of the 13 modules in verification/plan.txt. A build uses the pinned Lean toolchain and Mathlib. Populate the dependency cache before building. Do not start a whole-project build. Keep enough memory free for the host.

In a Linux user systemd scope, after confirming that the memory controller and swap limits work on the host, an example command is

~~~sh
systemd-run --user --scope --property=MemoryMax=4G --property=MemorySwapMax=0 python3 -B tools/build_lean_project_bounded.py --module TetraStereo.Combinatorics.UniversalSpinSeam
~~~

If the aggregate limit cannot be enforced, stop at the planning step. The helper itself never sets that limit.
