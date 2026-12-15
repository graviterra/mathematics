# 004 · Binary coverage and integer lattice obstructions

**Can every input select the same vertex while the number of lattice classes doubles?**

Yes. In one construction, 25 edges can exchange their right endpoints. Start with each edge attached to its original destination. Swapping two destinations joins two cycles of the permutation. It halves the number of classes. Swap back and the number doubles. The decoder keeps selecting the same vertex for every input, even as individual signs change.

[Try the endpoint exchange](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/one-decoder.zip) by opening `swap.html` in the extracted folder. [Read the cycle argument](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/one-decoder.pdf).

## What the graph measures

Use a simple bipartite graph with h vertices on each side, where h is a power of two at least four. Require an odd edge count and no isolated vertices. Select whole components with an even number of vertices on each side in total. **No such selection may contain exactly two vertices on either side.**

These selections form a binary vector space K under symmetric difference. The [sign equations in Sections 10–11](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/seam-note.pdf#page=11) give each edge two signs. Let L be the set of integer points in the real span of all solution rows. Let Γ consist of integer combinations of half-differences of rows. Two points in L share a class if their difference lies in Γ.

The written theorems identify L/Γ with K. The dimension of K is the real rank of the sign rows minus the dimension of the image of Γ under coordinatewise reduction modulo two. The **maximum gap is ⌊(2h − 3)/5⌋** within this family.

| At h = 64 | Edges | Rank gap | Lattice classes |
|---|---:|---:|---:|
| Extremal forest | 101 | 128 − 103 = 25 | 33,554,432 |
| Fixed decoder, permuted destinations | 125 | Every value from 1 to 25 | Every power of two from 2 to 33,554,432 |

## What the evidence covers

- **Prior work.** [Egawa’s Theorem 2](https://doi.org/10.3836/tjm/1270042110) supplies zero-sum partitions used to label graphs. [K03](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/novelty/reviews/K.md#k03) identifies the additional restrictions behind the proposed sharp bound.
- **Computation.** The [graph replay](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/seam.zip) includes the [101-edge example](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/papers/data/seam/reports/family.json). The [endpoint replay](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/papers/data/one-decoder/verify.py) tests representatives of all cycle types at 64 vertices per side.
- **Lean.** Seven [additive lemmas](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactFactorSeam.lean#L28-L143) cover collisions, exact coverage and related properties. The graph classification and maximum rely on written proofs.

## Can equations generate the other half?

At h = 4 the five-edge example has ten exposed signs and one internal pair. A complementary list of 128 rows on the ten exposed positions supplies exactly two opposite signings for every even eleven-bit word. Its real span contains 256 sign rows. Can an opposite system with extra internal pairs achieve exact coverage while including every sign solution of its homogeneous real equations? That realization remains open.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
