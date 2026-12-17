# Independent readings and the geometry of their sums

**Research record, 16–17 December 2026.** We repaired a failed independence test and derived a simpler criterion for the addition law in the [proposed absolute shtuka framework, Definitions 4.1–5.3](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11). The constructions are restricted. This package makes no claim of historical priority or of constructing an unrestricted absolute shtuka.

## Main result

[Recovering the operations from the laws](REDUCTION.md) gives a written proof for arbitrary admissible paths. Assume the required Gaussian law on each pair of paths describing nested information, called (O2). Then positive scaling and lift invariance follow. Moreover,

**Adding filtrations agrees with combining disjoint experiments if and only if every disjoint pair has zero covariance.**

The source independence axiom (A2) suffices for this covariance condition. The converse here only gives zero covariance. Full independence of all matrix constructions is a stronger requirement. The proof includes negative jumps, infinite-length subspace lattices and the four-flag calculation. The central mechanism is that a common sum is fixed by the two endpoints and the prescribed distances to them.

## The repair and its limits

Take two fair bits, their parity, and a third independent bit. A line is the first three readings. An outside point is any reading independent of their full information. A median step is the part of a flag whose score is at least zero. Define the spread as the dimension of the sum of the steps less that of their common intersection. A pair has spread $1/2$. The gain is the increase in spread on including the third point of the line.

| Experiment or requirement | Median gain | Evidence |
|---|---:|---|
| Symmetrized rational exterior lift | $1/28$ | [Fails the two outside rank tests by $1/112$](previous/EXTERIOR.md) |
| Correct both outside ranks with the basic pair and basis data | At least $1/22$ | [Pencil bound](PENCILS.md) |
| Full line versus outside independence on median constructions | At least $1/19$ | [Coupled rank proof](PENCILS.md) |
| Add the common sum and Gaussian tail laws | At least $(53-\sqrt{465})/586$ | [Tail proof](TAIL.md) |
| Explicit 128-dimensional rational repair | $3/32$ | [Construction](REPAIR.md) and [copy classification](HISTORY.md) |

The 128-dimensional block gives ranks 24 and 100 for the line intersection and sum. Their ranks inside the outside step are exactly 12 and 50. Every matrix construction on either side has an exact product decomposition. The magnitude lift preserves this result for every real threshold on the seven positive readings. The same block does not supply a common sum for all pairs on a line. The optimum for median-only independence remains between $1/19$ and $3/32$.

[Two continuations](HISTORY.md) proves that the same median spaces and identical pairwise laws at every threshold permit different three-way spreads. At the upper quartile the two values are $139/256$ and $511/1024$. Their difference is $45/1024$.

[The signed construction](SIGNED.md) takes a different route. It handles arbitrary weighted chains of binary linear readings on three bits, including negative times. Its exact disjoint independence and one-path Gaussian laws coexist with a computable failure of the prescribed nested covariance. The addition error attains the general upper bound in [Section 5](REDUCTION.md).

[Research hypotheses and counterexample targets](HYPOTHESES.md) distinguishes mathematical implications, candidate conjectures, analogies and finite evidence. For this route the outstanding construction should realize the prescribed nested Gaussian laws on the same structure as exact independence. An unrestricted construction would additionally require arbitrary finite supports and partitions, relabellings, replication and the arithmetic axioms together.

## What was checked

* [AbsolutePencils.lean](lean/TetraStereo/Combinatorics/AbsolutePencils.lean) checks the rational incidence inclusion, rank identities under explicit hypotheses, the shared deficit estimate and the median lower bound.
* [AbsoluteHistory.lean](lean/TetraStereo/Combinatorics/AbsoluteHistory.lean) checks the multiplicity equations, halving, quartile arithmetic, residual estimates and the quadratic optimization under the given tail estimates.
* [AbsoluteGrid.lean](lean/TetraStereo/Combinatorics/AbsoluteGrid.lean) checks local grid inequalities, exhaustion of cell bounds, a quantitative midpoint implication and constancy of bounded convex functions on the full line.
* [Finite replay](verify_atom.py) checks 196 integral basis cases, the 28 cuts for each of three multiplicity choices and the two quartile rank calculations. See [finite output](evidence/finite.log) and [Lean logs](evidence/).

The geometric assembly, probability arguments, limit constructions, hypotheses-to-rank derivations and the entire operation theorem are written proofs. The Lean modules verify parts of those arguments with their explicit hypotheses. The independent Python tests check finite instances. The earlier notes under [previous](previous/) supply background and their earlier bounds retain their original scope.

## Replay

From an extracted archive run the following with Python 3.10 or later.

~~~sh
sha256sum -c SHA256SUMS
python3 -B verify_atom.py
bash lean/replay.sh /path/to/prepared/stereolib-lean
bash lean/replay.sh /path/to/prepared/stereolib-lean --run
~~~

The third command prints the three single-module plans. Inspect them before using the final command. The Lean replay requires the [pinned Stereolib helper](https://github.com/graviterra/stereolib-lean/tree/cbadeccc4b30f8078563c474576c7cf46ed14544), a matching precompiled Mathlib cache, the pinned Lean toolchain, user systemd scopes and cgroup v2 memory limits. It builds in a temporary project one module at a time and invokes the kernel checker on that module. The cap is 4 GiB with swap disabled. No umbrella target is requested.
