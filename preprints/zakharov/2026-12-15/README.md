# Zakharov’s stabilization conjecture in dimension five

**For all sufficiently large primes, the maximum size of a subset of 𝔽<sub><i>p</i></sub><sup>5</sup> with only constant zero sums of length *p* equals the maximum vertex count of a hollow rational polytope in dimension at most five.**

[Lean theorem](lean/TetraStereo/Combinatorics/FiveStable.lean#L39) · [Proof guide](zakharov/README.md) · [Geometric argument](zakharov/CLOSURE.md) · [Reproduce the result](REPLAY.md) · [Build and axioms](evidence/lean-confirm.log) · [Kernel replay](evidence/kernel-replay.log)

Choose a set of five-coordinate vectors over the field of *p* elements. Pick *p* vectors from the set, allowing repetitions. We want their sum to vanish only if all *p* picks were the same vector. How large can such a set be?

[Zakharov’s Conjecture 1.6](https://arxiv.org/pdf/2002.09892#page=4) predicts that for each fixed dimension the answer eventually stops changing with the prime. A single geometric quantity should give the answer. In dimension five, there exists a natural number *M* such that every prime *p* ≥ *M* satisfies

> <i>w</i>(𝔽<sub><i>p</i></sub><sup>5</sup>) = <i>L</i>(5)

Here <i>w</i>(𝔽<sub><i>p</i></sub><sup>5</sup>) is the maximum set size and *L*(5) is the geometric maximum.

The meaning of “hollow” matters. To test a rational point, take the **smallest face** containing it. Form the integer affine combinations of the vertices of that face. If the point is one of those combinations it must be a vertex. The [face proof](lean/TetraStereo/Combinatorics/FaceCarrier.lean) and [lattice proof](lean/TetraStereo/Combinatorics/FaceLattice.lean) relate this definition to the integer calculations used in the proof. [The vertex condition](lean/TetraStereo/Combinatorics/FaceVertices.lean) excludes repeats and redundant points.

## What the proof settles

[`conjecture_1_6_five`](lean/TetraStereo/Combinatorics/FiveStable.lean)<br>
Eventual equality in dimension five using rational faces and intrinsic lattice points

[`through_five`](lean/TetraStereo/Combinatorics/FiveStable.lean)<br>
Stabilization for each dimension up to five

[`Geometric.polytope_sizes`](lean/TetraStereo/Combinatorics/FaceVertices.lean)<br>
Equivalence of the attainable vertex counts in the two formulations in every dimension

[`three_exact`](lean/TetraStereo/Combinatorics/FiveGrid.lean)<br>
*L*(3) = 9

[`edel`](lean/TetraStereo/ZakharovEdel.lean)<br>
42 ≤ *L*(5)

**Scope.** The proof gives neither the value of *L*(5) nor an explicit prime threshold. The conjecture quantifies over all fixed dimensions. Dimensions above five lie beyond the conclusion here.

## How a finite computation proves an eventual statement

1. **Assume failure at arbitrarily large primes.** The lower bound already holds eventually. Restrict the counterexamples to exactly *L*(5) + 1 labels. A common system of bounded integer rows captures their affine information. [From primes to integer rows](zakharov/README.md#from-recurrence-to-a-hollow-projection)
2. **Constrain the geometry.** The proof eliminates the planar alternative and reduces the surviving families to a tetrahedron. The key three-dimensional classification normalizes the heights over an interior lattice triangle. Five layouts and 25 choices of height intervals cover its general branch, including unbounded tails. [Spatial proof](zakharov/CLOSURE.md#controlling-the-height)
3. **Force a missing table entry.** The [large-face argument](zakharov/ACTUAL_FACES.md) proves that a counterexample must have a facet of mass 19 or 20 whose ten counts are absent from a list of 2,604 oriented rows.
4. **Prove there is no such entry.** Seven combinations of mass and model survive the filters. Each projection delivers a row in the list. In the most heavily populated model, three directions constrain one another because only side midpoints are counted twice. [The pyramid argument](zakharov/CLOSURE.md#why-three-directions-suffice) · [The tetrahedron argument](zakharov/EIGHT.md)

[`table_complete`](lean/TetraStereo/Combinatorics/FiveStable.lean) supplies the last table implication. [`Grid.solid`](lean/TetraStereo/Combinatorics/GridSolid.lean) supplies the spatial classification. The final theorem takes neither as a hypothesis.

## Verification and attribution

This research package contains the 470 Lean sources in the dependency closure of one theorem module, scripts for regenerating selected certificate data, the earlier study and verification records. The final dependency check reports only `propext`, `Classical.choice` and `Quot.sound`. A [second pass](evidence/kernel-replay.log) with `leanchecker` replayed the declarations in all 470 modules. The Python programs propose certificates and perform cross-checks. Lean checks the mathematical implications.

Graviterra research with ChatGPT Astra, 15 December 2026. The [proof guide](zakharov/README.md#origin-of-the-reduction) records the relationship to Zakharov, Edel, Peng, Wu and the archived study. This is a computationally assisted research release pending independent mathematical review. It makes no historical priority claim.
