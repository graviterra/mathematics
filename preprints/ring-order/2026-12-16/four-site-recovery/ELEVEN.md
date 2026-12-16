# Five marked sites can require six-site measurements

[Eleven-site proof](../lean/TetraStereo/Combinatorics/FourEleven.lean) · [Six-site witness](../lean/TetraStereo/Combinatorics/FourSix.lean) · [Infinite family](../lean/TetraStereo/Combinatorics/FourFrontier.lean)

Place five marks on an eleven-site ring. Number the sites from zero. Compare

    X = {0, 1, 2, 3, 6}
    Y = {0, 1, 2, 3, 7}.

One mark moves by a single step. Every invariant measurement through order five gives the same answer on both rings. They are inequivalent even if the observer may choose any origin, choose any invertible step as the generator, and reverse all colors.

## A counter that resolves the ambiguity

For each of the 121 ordered start-step pairs (a,d) modulo 11, inspect the six positions

    a, a+d, a+2d, a+3d, a+5d, a+6d.

Count the pairs where an odd number of inspected bits are marked. The exact answers are **52 for X** and **68 for Y**. Lean checks these integers using kernel reduction in `Eleven.witness`. The six-site counter is invariant under the allowed changes of coordinates and colors. Different values therefore certify different orbits.

The upper bound is also exact at this length. Every eleven-site ring has a color appearing at most five times. The order-six minority theorem therefore identifies every such ring. The pair above proves that order five can fail. See `Eleven.exact_six`.

## Why none of the four-site tests distinguish the pair

For a function f of bits, the finite difference in bit i is the value with i set to true minus the value with i set to false. [FourDifference](../lean/TetraStereo/Combinatorics/FourDifference.lean) proves that this operation lowers polynomial order by one. Every fifth difference of a polynomial of order at most four vanishes.

Evaluate the fifth difference along the five sites of X at the all-zero word. This expresses f(X) as a signed sum of f on proper subsets of X. Do the same for Y. The signs depend only on subset size. The proper subsets pair off by size and affine equivalence. Those using only sites 0, 1, 2, 3 are identical in both expansions. For the remaining fifteen, the table gives a bijection. Each affine map sends the subset in the first column **together with 6** to the subset in the second column **together with 7**. All arithmetic is modulo 11.

| Other sites in X | Other sites in Y | Map |
| --- | --- | --- |
| Empty | Empty | 3i |
| 0 | 0 | 3i |
| 1 | 1 | 2 + 10i |
| 2 | 2 | 4 + 7i |
| 3 | 3 | 6i |
| 0, 1 | 0, 3 | 3i |
| 0, 2 | 0, 1 | 7 + 8i |
| 0, 3 | 1, 2 | 1 + 2i |
| 1, 2 | 0, 2 | 4 + 7i |
| 1, 3 | 1, 3 | 10 + 8i |
| 2, 3 | 2, 3 | 4 + 7i |
| 0, 1, 2 | 0, 1, 2 | 2 + 10i |
| 0, 1, 3 | 1, 2, 3 | 1 + 2i |
| 0, 2, 3 | 0, 1, 3 | 6i |
| 1, 2, 3 | 0, 2, 3 | 4 + 7i |

The paired contributions cancel for every affine-invariant polynomial of order at most four. With global color reversal required, the entire fifth-order record factors through the fourth-order one by [parity](../lean/TetraStereo/Combinatorics/FourThreshold.lean). This proves simultaneous failure for all those measurements and hence for every decoder operating on their outputs.

This also explains why the two rings differ. Each proper subset can be matched separately. The six-site witness rules out one common transformation matching them all.

## From one pair to arbitrarily large rings

For any positive integer m, use length 11m. Mark only the following sites

    Xₘ = {0, m, 2m, 3m, 6m}
    Yₘ = {0, m, 2m, 3m, 7m}.

All remaining sites are zero. There are still exactly five marks in each ring.

The proof uses two general facts. First, on an unbalanced layer of fixed weight, the total weight can select one of the two color choices. Multiplying a test by the difference between the current weight and the complementary weight removes the unwanted orientation. This costs one degree, recovered by the parity identity at even order.

Second, restricting a test on the large ring to configurations supported on the equally spaced sites preserves polynomial order. Every affine reindexing on the small ring lifts to one on the large ring. This uses surjectivity of the reduction of units and holds even when m is divisible by 11. Restriction therefore preserves the indistinguishability of the two inputs. Conversely, an occupied site forces the translation of a putative match to lie in the embedded subgroup, so a match would descend to the small ring. Global color reversal is impossible because the two weights sum to ten.

[Spacing.transport](../lean/TetraStereo/Combinatorics/FourTransport.lean) and [Spacing.reflect](../lean/TetraStereo/Combinatorics/FourFrontier.lean) formalize the argument. [Eleven.boundary](../lean/TetraStereo/Combinatorics/FourFrontier.lean) gives the resulting sharp guarantee. Four-site counts recover every ring with at most four minority bits. With five minority bits, even the full invariant order-five record can fail. Six-site counts recover every ring with at most six minority bits. For the larger lengths the theorem guarantees a separating six-site count without prescribing the same offsets or the same numerical totals as at length eleven.

The count limit and the sparse reconstruction limit address different questions. The four-site block-length theorem remains valid even when the damaged arrangement itself cannot be identified.
