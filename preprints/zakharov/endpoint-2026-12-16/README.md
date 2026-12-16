# Why 124 vertices are impossible in dimension five

**Lean proves 42 ≤ L(5) ≤ 123 and L(4) ≤ 33.** The proof in dimension five turns on a surprising alternative. If the supporting equations have high rank, they force an impossible interpolation formula. If their rank is low, at least 122 vertices have to fit into room for 121.

[The interval in Lean](lean/TetraStereo/Combinatorics/EndpointResult.lean#L37) · [Dimension four](lean/TetraStereo/Combinatorics/NarrowBound.lean#L138) · [Verification](REPLAY.md) · [Complete source archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/endpoint-2026-12-16/reproduction.zip)

## The question

How many vertices can a rational polytope in at most five dimensions have if it is hollow in [Zakharov’s sense](https://arxiv.org/pdf/2002.09892#page=4)? To test a point, take the smallest face containing it. The point counts as integral if it is an integer combination of that face’s vertices with coefficients summing to one. Only the vertices themselves may pass. The maximum is L(5).

The [previous interval](https://github.com/graviterra/mathematics/tree/97c2d93739ed0e2c7dc31017b34175dd1c74ee56/preprints/zakharov/two-2026-12-16) left 124 as a possibility. We exclude it. The lower bound of 42 comes from Edel’s construction. Existence at 123 remains open. By the [two-sided threshold theorem](https://github.com/graviterra/mathematics/tree/335e59989b7c098feb67b9ea3fe2df6833b92ca0/preprints/zakharov/threshold-2026-12-16/), the interval also holds for the finite-field maximum for every prime above T(106).

The proof builds on the marked-face and contraction methods of [Peiwei Wu and Qian Peng, §4](https://doi.org/10.5281/zenodo.25068162). Their general bound gives 124 in dimension five and 33 in dimension four. Here the additional step in dimension five uses many supports simultaneously. No result from that preprint is assumed as a Lean axiom. Independent mathematical review and a priority assessment remain open.

## First count how many equations there must be

Assume the maximum is at least 124 and normalize an attaining configuration in integer coordinates. An ordinary integral point in those coordinates can still fail the intrinsic test on its face. Record which vertices occur with positive weight in a convex representation of such a point. Keep the inclusion-maximal sets arising from integral points and discard singletons. We call these sets supports. A point is private if exactly one support contains its representing vertices.

Each support has a [nonnegative affine form](lean/TetraStereo/Combinatorics/SlotNormal.lean) vanishing precisely on its vertices among the given labels. Every three such forms are linearly independent. Let M count the supports. Group the vertices by the parity of their five coordinates, giving 32 classes.

* In a class with m vertices and D incidences with supports, [4m ≤ D + 7](lean/TetraStereo/Combinatorics/SlotEleven.lean). The key case is a class with five or more vertices. Each lies on at least three supports and at most seven lie on exactly three.
* Each support [reserves parity capacity](lean/TetraStereo/Combinatorics/SlotCapCount.lean) through its private points. The reservations are disjoint. Each support contains at most 34 vertices by the bound used here.

Summing gives **4n + 7M ≤ 34M + 224** for n vertices. Already at n = 124 this requires [at least eleven supports](lean/TetraStereo/Combinatorics/SlotEleven.lean#L71).

## High rank forces a quadratic contradiction

The vector of all monomials through degree four has 126 coordinates. The n vertex vectors are independent. The remaining quotient has dimension at most two. The [common section](https://github.com/graviterra/mathematics/blob/1ee6bf567fbf58684cfd44bb08333716c874bc4d/preprints/zakharov/interior-2026-12-16/lean/TetraStereo/Combinatorics/LiftSectionRational.lean#L63) lifts every private point’s class to its vector plus a correction using only the vertices of its own support.

1. Contract a lifted vector with two supporting forms. On a point vector this multiplies its degree-two vector by both form values. Fix the first form and the lifted vector. [At most two choices](lean/TetraStereo/Combinatorics/ActiveDetect.lean#L55) of the second supporting form give a nonzero answer.
2. Any nonzero coordinate of such a test therefore detects at most two supports. Removing those supports cuts the rank by at least one. Four rounds would leave at least three forms of rank at most two, contradicting triple independence. Thus [at least five forms](lean/TetraStereo/Combinatorics/ActiveResult.lean#L28) give zero against every supporting form on every lift.
3. Suppose the total rank is at least five. Choose a support F so that its form together with those five spans at least four dimensions. Take a private point of F. Its own form kills its lift. Contracting that lift once with any form in the chosen span gives a cubic tensor killed by every supporting form. [One coordinate determines such a tensor](lean/TetraStereo/Combinatorics/SilentAxis.lean#L66), so [at least three independent forms](lean/TetraStereo/Combinatorics/SilentKernel.lean#L39) kill the lift on the first contraction.
4. This [confines the correction to at most four vertices](lean/TetraStereo/Combinatorics/SilentFlat.lean). Contract twice with one of the five forms from a different support. It is positive at our point. The resulting identity expresses the point’s quadratic vector using at most four old vertices. [Quadratic interpolation rules this out](lean/TetraStereo/Combinatorics/ActiveSquare.lean).

## Low rank runs out of parity classes

Set aside vertices lying on every support. At rank at most four, take five remaining vertices of the same parity. A linear dependence of their evaluations, together with the signs of the forms, puts [at least four on a single support](lean/TetraStereo/Combinatorics/LowFive.lean).

* Two supports cannot share [three vertices of this class](lean/TetraStereo/Combinatorics/LowTriple.lean). Their pairwise midpoints would violate uniqueness of the point shared by precisely these supports.
* On one support, a fixed vertex can have [at most two partners with a second common support](lean/TetraStereo/Combinatorics/LowNeighbour.lean). Three would give a matrix with zero diagonal and positive off-diagonal entries. Its determinant is positive, forcing [four independent incident forms](lean/TetraStereo/Combinatorics/LowFan.lean) where at most three are possible.
* It follows that each support holds [at most four](lean/TetraStereo/Combinatorics/LowBlock.lean) of these vertices. In a block of four, each vertex has a partner whose pair is private to that block. [Seven vertices are impossible](lean/TetraStereo/Combinatorics/LowSeven.lean). Take three outside a block of four and add any private pair. The four-of-five rule forces a second block through the outside triple and one member of the pair. The triple determines that block uniquely. The resulting restrictions on all the private pairs are incompatible.

There are [at most six remaining vertices per parity class](lean/TetraStereo/Combinatorics/LowResult.lean). The rank is at least three, so at most four vertices were set aside. With at least 120 remaining and eleven reservations, some class has at least five vertices. Its incident rank forces total rank four. That [leaves at most two vertices set aside](lean/TetraStereo/Combinatorics/LowEnd.lean), hence at least 122 remaining.

The block of four supplies [two distinct shared points](lean/TetraStereo/Combinatorics/LowPairSupply.lean). If their parities coincide, at most one vertex can use that parity. Otherwise each parity holds at most two. Either way [at least five further places are lost](lean/TetraStereo/Combinatorics/LowPair.lean#L55) outside the reservations. The [total capacity](lean/TetraStereo/Combinatorics/LowBudget.lean#L77) is at most **32 × 6 − 11 × 6 − 5 = 121**.

## Companion bounds and scope

A [separate cubic argument](lean/TetraStereo/Combinatorics/NarrowBound.lean) excludes 34 vertices in dimension four, sharpening the intermediate bound of 34 used in the count. Two distinct maximal supports in the five-dimensional unit configuration have [at most nine common vertices](lean/TetraStereo/Combinatorics/SlotFlatSharp.lean#L31). Neither companion theorem is an extra hypothesis of the interval.

At 123 vertices the quotient has dimension three. The two-dimensional argument for sparse contractions no longer follows, and the construction of the common section also needs justification in that dimension. This proof does not determine either exact maximum.

Graviterra · Research with ChatGPT Astra · 16 December 2026
