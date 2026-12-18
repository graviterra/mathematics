# Seven readings with four directions per point

[**Start with the construction and sharp bound**](FOUR.md) · [Matrices](matrices.json) · [Lean certificate](FourDirections.lean) · [Kernel log](fresh-kernel.log)

Combining the spin-symmetry, ring-noise and Gaussian-filtration work gave a finite rational example with exact matrix independence and worst signed mean squared error **1/2**. Every distinct same-sign frame pair attains that value. A written lower bound shows that the example is optimal among the count-based exterior systems in [the statement](FOUR.md#optimality-with-arbitrarily-many-slots-and-nonlinear-scores). The goal of error tending to zero in arbitrary rational models remains open.

## Where the search goes next

[The reduction](RESEARCH.md) separates the geometry from its numeric scores. A candidate no longer needs to look Gaussian at the search stage. For an exactly independent signed seed, normalized tensor replication gives Gaussian limits without changing its error. A symmetric version of the search needs just one elementary frame comparison. Once a choice of subspaces is fixed, a rank-based linear program optimizes the mean absolute error. The note proves why a sequence of such optima tending to zero is enough, even without an initial bound on the tails. [Two further obstructions](BOUNDARIES.md) cover more general exterior scores and the depth of the algebras preserving a line.

The concrete next experiment is to change how different plane decompositions fit together. There are 28 complementary choices of a point and dual with nonzero pairing, and 28 unordered frames. Join a frame to each of its three choices. The graph has 56 vertices, 84 edges and 29 independent cycles. Each positive or negative label occurs on a connected subgraph. A candidate may use a different tensor decomposition at every complementary choice. Enforce the same subspaces wherever the label recurs, and require the chosen identifications around each fundamental cycle to compose to the identity. Do not assume that the decompositions come from one exterior basis. Apply the score program only to compatible choices. No construction achieving vanishing error by this route is known here.

## What was checked

| Claim | Evidence |
|---|---|
| Sizes, all 21 zero pairings and all 28 determinants of magnitude one | Lean 4.28.0 kernel replay, with the explicit four-by-four formula |
| Seven line ranks and 28 frame ranks on each side, all 756 signed comparisons | [Exact Python/SymPy reconstruction](four.py) and [output](four.log) |
| The original and modified one-direction examples, relabellings and frame distances | [Enumeration](check_bridge.py) and [output](replay.log) |
| Score optimization on one comparison of the four-direction example | [Breakpoint and rank computation](line_fit.py) and [output](line_fit.log) |
| Full matrix independence, nonlinear optimality and the general search reductions | Written proofs, reviewed separately |

## Reproduction

The finite checks used Python 3.14.4 and SymPy 1.14.0. Run the commands from this directory. The last line of the reconstruction is the integer matrix data.

~~~sh
sha256sum -c SHA256SUMS
python3 -B four.py
python3 -B check_bridge.py
python3 -B line_fit.py
~~~

For the optional focused Lean replay use a prepared TetraStereo checkout with its bounded helper, matching Lean toolchain and cached packages, user systemd and cgroup v2. Inspect the plan first. There should be exactly one selected target. The script limits its process tree to 4 GiB and allows no swap.

~~~sh
export TETRASTEREO_ROOT=/path/to/TetraStereo
bash replay.sh
bash replay.sh --run
~~~

Research snapshot examined on 18 December 2026. The source repositories were [Graviterra Mathematics](https://github.com/graviterra/mathematics/tree/7d6dba161665e5fdfc303938e7ca952d15c2d297) and [Stereolib](https://github.com/graviterra/stereolib/tree/f4f943837ac8c4cbaae58e896f746ec5a648baa6). These notes make no historical novelty claim.
