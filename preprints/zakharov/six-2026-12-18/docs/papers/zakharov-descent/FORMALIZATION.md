# Formal status of the six-dimensional descent

**Dimension six is open.** The strongest combined Lean result is now an equivalence. In [WithFive.lean](WithFive.lean), `conjecture_six_iff` proves

$$
 \left(\exists M\ \forall p\ge M,\quad p\text{ prime}\ \Longrightarrow\quad
 w(p,6)=L(6)\right)
 \quad\Longleftrightarrow\quad
 \neg\,\mathrm{Critical}(L(6)+1).
$$

The Lean endpoint uses `Geometric.polytopeMax 6`. The existing `Geometric.polytopeMax_eq` identifies it with the intrinsic maximum. The wrapper supplies dimension five from the [mathematics proof](https://github.com/graviterra/mathematics/tree/af8beb815ae5986d55eb694288ff337e45ade589/preprints/zakharov/2026-12-15/lean). Its older `exceptional_six` still gives $97\le L(6)+1$ and `Residual (L 6 + 1)` from failure. The converse here uses the exact prime-field presentation retained in [Critical](../../../TetraStereo/Combinatorics/ZakharovSixCritical.lean). No converse for an arbitrary characteristic-zero [Residual](../../../TetraStereo/Combinatorics/ZakharovSixResidual.lean) witness is asserted.

The [local entry point](../../../TetraStereo/Combinatorics/ZakharovSix.lean) checks the declarations in namespace `Zakharov.Six`. Its `stable_iff_no_critical` takes `Stable 5` explicitly. No proof that the critical class is empty has been found.

## Allowing one exceptional terminal direction

[ZakharovSixEscape](../../../TetraStereo/Combinatorics/ZakharovSixEscape.lean) gives a field-valued double annihilator argument in `realize_field` and `Reaches.missed`. Theorem `exchange_exposed_covector` needs one common covector only on the exact exposed supports. Theorems `exchange_one_line` and `exchange_after_test` respectively admit an arbitrary exceptional silent line and different first tests that vanish in the chosen direction. They construct a higher projection on the same number of labels.

For the [pyramid](escape.md), [PyramidCover](../../../TetraStereo/Combinatorics/ZakharovSixPyramidCover.lean) proves `exchange_binary_parent` for any number of heights, including binary readings with zero height component. In `Pyramid.middle_card_le`, the weighted simplex coordinates give the comparison cover. One comparison using the whole ground supplies the primary covector. With at least 28 ground labels, site caps of nine, the edge and middle-nine caps, the selected-side tests at 19 and 21, and maximal rational rank, Lean bounds the actual middle population by 44. `Pyramid.last_tables` checks the final three ordered possibilities, only one at 100, **assuming** middle mass at most 42, two ordered short sides, the indicated line test and the layer inequalities. The unqualified geometric reduction to 101 at maximal rank three remains written.

For the [binary tetrahedron](tetrahedron-binary.md), [BinaryFaces](../../../TetraStereo/Combinatorics/ZakharovSixBinaryFaces.lean) proves `exchange` and `excluded` assuming the four readings and eight rational layers. No rank condition on the readings is needed for exchange. With a common frame, `rationalize` gives full rational specialization. `excluded_of_census` combines the label score identity, matching contradiction and cube arithmetic. It requires the two score bounds, the edge certificate, rationality above 20 and a cube model for a nonrational level of size 20. The [independent Python census](../../../validation/check_zakharov_binary_faces.py) reproduces the table counts, six surviving pairs and incompatible opposite corner values. Deriving the numerical tests from the geometry and connecting the enumeration to the Lean hypotheses remain separate obligations.

For the [rank-four simplex](quartet-cycle.md#removing-all-conditions-on-the-fifth-facet), [FourFacets](../../../TetraStereo/Combinatorics/ZakharovSixFourFacets.lean) proves `SimplexFour.labels_bound` on a list of sites with repetitions. It checks the inventory, incidence and midpoint inequalities and gives the $L(6)$ bound. It takes the coordinate restrictions, site caps, local line and hexagon exclusions and an $L(5)$ bound on the fifth facet as hypotheses. The geometric derivation of those inputs remains written.

For [independent sign changes](signs.md), [Signs](../../../TetraStereo/Combinatorics/ZakharovSixSigns.lean) proves the orbit counts through dimension six. `Signs.six_bound` uses the missing-coordinate antichain and saturation rules, exclusion of the four-cycle pattern on five-dimensional cuts, and squared amplitude ratios on disjoint residual edges. [SignRatios](../../../TetraStereo/Combinatorics/ZakharovSixSignRatios.lean) derives the ratios and the full three-orbit table from zero patterns, primitive rows and the obstruction to simultaneous witnesses. [SignSquare](../../../TetraStereo/Combinatorics/ZakharovSixSignSquare.lean) gives four explicit tests covering all sixteen orders. The theorem `transfer_certificate` supplies per-axis rational probabilities and integer transfers, with coprime positive units on a visible fifth coordinate. The bound `Signs.Square.six_from_local` uses `Rules`, `PairComparisons` and `SquareData` on the corresponding cuts. The reduction from admissibility, including orbit saturation, aligning the two tables and assembling the full signed and positive distributions, remains written.

## What the new criterion adds

Fix a field $K$ presented as an exact quotient of a product of prime fields along a nonprincipal ultrafilter, with the primes tending to infinity. For $n=L(6)+1$, maximize the number $h$ of rational coordinates among **all admissible arrays of size $n$ over that field**. This allows different points, projected sites, multiplicities and readings. One of $h=2,3,4$ must occur in a failure. Every admissible competitor at that maximum satisfies the following tests.

* Every rational row $r$ leaves some active support on $(X,r)$ whose rational affine relations have height images spanning the entire old height space over $K$.
* For every cover of the active supports with full height image there is a parent whose entire rational relation space lies in the joint span of locally undetectable relations of the parents.
* No nonzero weighting annihilates all monomials through degree five. Every affine section of dimension $d\le 5$ has at most $L(d)$ labels when given affine coordinates recovering those labels. In particular two heights allow four labels per site and nine on any projected line. Three heights allow nine per site.
* With two heights, every grouping fails at least one local compatibility test. For every grouping carrying one rational-valued covector per group and every frame, some direction outside its rational slopes has two cancelling height vectors $x,tx$, with $x\ne0$ and $t\notin\mathbb Q$, in its kernel. The one-support-per-group choice always has such covectors.

The first two tests and the moment condition are fields of `Blocked`. The two-height conditions are in `TwoHeight`. The section bounds apply independently to any admissible array over the same kind of field. See the [proof guide](exchange-criterion.md) for the constructions and the [17-label calculation](ratio-example.md) for the limits of these tests.

## A prescribed subspace and the chemistry connection

* [Directional compression](../../../TetraStereo/Combinatorics/ZakharovSixDirectional.lean) drops a line in a prescribed nonzero subspace $V$ unless an actual comparison is exposed to $V$. Its support must have height span containing $V$, and no rational-valued detector of the comparison may vanish on $V$. At maximal rank this obstruction occurs after adjoining every rational row, for every $V$.
* [Selective exchange](../../../TetraStereo/Combinatorics/ZakharovSixExposure.lean) gives a linear test on any cover of those comparisons, together with its necessary failure at maximal rank. The [combined half-size theorem](WithFive.lean#L44) applies before adjoining a row and uses the dimension-five bound. These are consequences of the existing hypotheses and do not change the definition of `Critical`.
* [WithSwitching.lean](WithSwitching.lean) uses the actual [molecular frame closure theorem](../../../TetraStereo/Combinatorics/UniversalPathLoop.lean#L60) to integrate nonzero rational transition factors. Its `six_switching` proves $n\le L(6)$ for a four-coordinate rational base with two heights, assuming an exposed cover, matching local rows and cycle closure. The [examples](directional.md#a-cycle-of-four-directions), [affine switching with permutations](affine-switches.md), [simultaneous perturbations](perturbation.md) and [mixed prism proof](mixed-prism.md) are written mathematics. Existence of a suitable replacement in general is open.

## Earlier necessary conditions

[Residual](../../../TetraStereo/Combinatorics/ZakharovSixResidual.lean) quantifies over a field of characteristic zero. Its construction uses a quotient of a product of prime fields. No embedding into the algebraic numbers is assumed.

For exactly $N=L(6)+1$ labels one of the pairs of dimensions $(h,6-h)=(2,4),(3,3),(4,2)$ must occur. In each case the array consists of $h$ rational coordinates $X$ and $6-h$ field coordinates $Y$.

* The differences in $X$ span the indicated rational space. No nonzero height covector takes rational values on **all** rational affine relations of $X$.
* Every mixed comparison has a rational-valued affine reading on its positive support distinguishing its positive mean from its signed integral combination. A different comparison on the same support may use a different reading. The equivalence with the local relation test is [admissible_iff_local](../../../TetraStereo/Combinatorics/ZakharovSixReadings.lean).
* No nonzero linear reading of the whole array takes only one or two values. This condition survives each change of coordinates.
* Some mixed comparison survives on $X$, but none uses every label.

When $h=4$, [Obstructed](../../../TetraStereo/Combinatorics/ZakharovSixResidual.lean) adds three obstructions. No common frame makes a primary reading available in a rational direction on every active support. No three directions suffice. In any grouping into pairs of directions, the labels shared across groups cannot have a common reading in the sense below.

## One reading on the shared labels

[The cut theorem](../../../TetraStereo/Combinatorics/ZakharovSixCorrection.lean) concerns two heights over a rational projection. A support is active if a mixed comparison using exactly those labels passes the test on $X$. Partition the active supports into groups. Within each group suppose one can use two primary directions, allowing a separate nonzero scale on each support. A primary direction is a nonzero covector whose values on projected relations lie in a single scalar multiple of the rationals.

Let $S$ contain every label occurring in supports from different groups. Suppose there is a nonzero covector $v$ such that
$$
 v\left(\sum_i d_iY_i\right)\in\mathbb Q
 \qquad\text{whenever}\qquad
 \operatorname{supp}(d)\subseteq S,\quad
 d\in\mathbb Q^N,\quad \sum_i d_i=0,\quad \sum_i d_iX_i=0 .
$$
Then a simultaneous rational replacement exists. There is no bound on the number of groups or independent relations on $S$. The covector may vanish on all those relations. If $S$ lies in one active support, admissibility supplies the covector. If each group is covered by two active parent sets, those parents supply the directions. The latter version is `six_active_cover`.

1. Change the second coordinate to $vY$ and subtract a single affine function of $X$ so that the second height is rational on $S$. The factorization in `correction` proves that such a function exists.
2. [Normalize each pair](../../../TetraStereo/Combinatorics/ZakharovSixOverlap.lean) with its own triangular matrix $(x,y)\mapsto(x+ay,by)$, $b\ne0$. This includes vertical and coincident directions. A primary test leaves a one-dimensional kernel. On this kernel one detected vector controls every other relevant vector, since evaluating the same rational-valued reading makes the proportionality factor rational.
3. [Choose one rational linear functional](../../../TetraStereo/Combinatorics/ZakharovSixPolynomial.lean) $f$ on the coefficient field with $f(1)=1$. Preserve the finitely many nonzero tests and determinants. The proof constructs a linear map with polynomial values whose evaluation at the original basis recovers the identity. A nonzero polynomial over the infinite field of rationals has a nonvanishing rational evaluation.
4. Apply $f$ in each frame and undo that frame with its specialized coefficients. For rational $y$ the answer is exactly $(f(x),y)$, independently of $a,b$. Hence the answers agree on $S$. [Clearing a common denominator](../../../TetraStereo/Combinatorics/ZakharovSixUnit.lean) gives an intrinsic configuration.

This still leaves cases where the union of the shared labels has no such covector. The test requires one reading on the entire union. Separate readings on the individual intersections do not establish its hypothesis.

## Finite-field proof chain

| Step | Checked result |
|---|---|
| [Lower bound](../../../TetraStereo/Combinatorics/ZakharovSixLower.lean) and [products](../../../TetraStereo/Combinatorics/ZakharovSixDouble.lean) | An explicit 96-label intrinsic configuration, $96\le L(6)$, the eventual lower bound and $L(d)L(e)\le L(d+e)$. |
| [Failure](../../../TetraStereo/Combinatorics/ZakharovSixFailure.lean), [field](../../../TetraStereo/Combinatorics/ZakharovSixField.lean) and [transfer](../../../TetraStereo/Combinatorics/ZakharovSixTransfer.lean) | Arbitrarily large exceptions yield configurations of size $L(6)+1$. The quotient field has characteristic zero and exact vanishing ideal. The existing character obstruction supplies the separating rows. |
| [Equality patterns](../../../TetraStereo/Combinatorics/ZakharovSixLiftRow.lean), [finite sections](../../../TetraStereo/Combinatorics/ZakharovSixBinary.lean) and [binary exclusion](../../../TetraStereo/Combinatorics/ZakharovSixNoBinary.lean) | Two auxiliary vectors keep the normal nonzero even for a constant reading. Two parallel levels cost at most twice the dimension-five bound. The dimension-five theorem and $2L(5)\le L(6)$ exclude this. |
| [Promotion](../../../TetraStereo/Combinatorics/ZakharovSixPromote.lean), [preservation](../../../TetraStereo/Combinatorics/ZakharovSixUnsplit.lean) and [segments](../../../TetraStereo/Combinatorics/ZakharovSixSegment.lean) | Replace a height by a rational reading and use coordinates on its kernel. A strict interior projected label on a line is a mean with every label present. Thus a one-dimensional projection either permits promotion or is binary. |
| [One remaining height](../../../TetraStereo/Combinatorics/ZakharovSixDirections.lean), [frames](../../../TetraStereo/Combinatorics/ZakharovSixFrame.lean) and [three directions](../../../TetraStereo/Combinatorics/ZakharovSixThree.lean) | A single height always descends. Two heights descend when primary directions are rational in a common frame, in particular for three directions. The fixed-label version retains every original rational height pair. |

## Geometric implications

These theorems use their own local hypotheses. The main implication above does not invoke them. An upper bound above 96 by itself cannot rule out a residual array.

| Module | What the theorem proves | What remains to apply it |
|---|---|---|
| [Gluing](../../../TetraStereo/Combinatorics/ZakharovSixGluing.lean) | The four affine corrections agree even across absent corners. A sum-of-squares estimate forces the discrepancy to vanish. | Supply the integral grid, active face comparisons with variation, full projection and row independence. This is distinct from constructing replacement readings. |
| [Tetrahedron](../../../TetraStereo/Combinatorics/ZakharovSixTetra.lean) | A triangle layer costs at most 24 under its site and line hypotheses. The panel counts give 115, 114, 101 and two bounds of 96 in the specified cases. | Derive the panel and site conditions, including the middle-nine input where used, and complete the replacement cases. |
| [Cube](../../../TetraStereo/Combinatorics/ZakharovSixCube.lean) and [exceptional plane](../../../TetraStereo/Combinatorics/ZakharovSixRank.lean) | Signed diagonal identities, twelve marked rows with mass at most 104 in the stated ordering, transfer of exterior rank, missing-site bounds and the rank-two rationality test. | Establish the occupancy and face hypotheses, remaining graph and coverage tests, and the final private-center specialization. |
| [Three-level sections](../../../TetraStereo/Combinatorics/ZakharovSixSection.lean) | In the cube model, the twenty-label profile is $(6,8,6)$. Nineteen gives $(5,8,6)$, $(6,7,6)$ or $(1,9,9)$ up to reversal. The last requires an end of size one. | Derive the caps and reading equations from geometry and address the other models. |
| [Pyramid](../../../TetraStereo/Combinatorics/ZakharovSixPyramid.lean) | The middle six-site load is at most 51 under the stated caps. At 105 the ground therefore has at least 45. Direct inequalities give the exceptional binary-layer tests. | Derive the caps, identify the interior supports, and apply compatible replacements. The full 104 bound is still a written result. |
| [Triangle quotient](../../../TetraStereo/Combinatorics/ZakharovSixQuotient.lean) | The specified $12,18,20$ cut contradicts a direct bound of 19. The two-side implications give 105 and 107 in their respective settings. | Derive the side and cut alternatives, local caps and splitting conditions. This does not eliminate all doubled-triangle projections. |

## Open proof obligations

One possible route is a classification of the arrays in `Critical`. Its exact field hypothesis allows reverse transfer. A proof from the larger class `Residual` would also suffice. Written arguments that work over the algebraic numbers still require justification when applied to the limit field.

* For $h=2$, the planar classification, the [middle-nine input](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/reflections-2026-12-16/lower16/MIDDLE_NINE.md) and the application of [triangle3](triangle3.md) are outstanding.
* For $h=3$, the spatial classification, the model exclusions and the derivation of the hypotheses in the table are outstanding. The coincident-direction tetrahedral case with two rational neighbors is excluded at maximal rank three by `Peak.no_coincident_tetra`. The remaining tetrahedral, pyramid and quotient configurations still need a construction or contradiction.
* For $h=4$, the existence of a successful replacement is open when every grouping fails the cancellation test. In particular, the existence of an irrational overlap alone does not exclude a rational lift with changed readings. The [bilinear elimination](pairing.md), [four-subspace argument](four.md), [slope changes](slopes.md) and general [patch compatibility test](patches.md) have not been formalized here. Even their written versions require additional conditions.
* The older localized constructions, planar polynomial and lattice arguments for the four multiplicity patterns, examples, universality claims, and finite enumerations outside the stated implications remain separate written or computational evidence. The [directory guide](README.md) links to them. This ledger gives the positive list of verified results.

## Sources and verification

The ten imported files are byte-identical to the [dimension-five Lean sources](https://github.com/graviterra/mathematics/tree/af8beb815ae5986d55eb694288ff337e45ade589/preprints/zakharov/2026-12-15/lean/TetraStereo). They are `ZakharovLower`, `ZakharovGlue`, `EmptySimplexPacking`, `EmptySimplexContraction`, `PhaseCompare`, `PhaseLift`, `PhaseMean`, `PhaseObstruction`, `PhasePeak` and `PhaseSpan`. The existing `KernelOnly` is identical too. The upstream Lean code and this project have the same [Apache 2.0 license](../../../LICENSE). An earlier upstream revision checked during this work was `7d6dba161665e5fdfc303938e7ca952d15c2d297`. Its dimension-five Lean tree has the same Git object as the pinned snapshot.

The focused entry point is `TetraStereo.Combinatorics.ZakharovSix`. Its 65 local modules include 54 `ZakharovSix` files. The check used Lean 4.28.0, the pinned Mathlib packages and the [bounded build procedure](../../BUILDING.md) in isolated source mirrors. The final targets ran under an 8 GiB aggregate limit with swap disabled. The focused build reused earlier dependency artifacts and checked 231 distinct declarations with `assert_kernel_only`. The three release targets together select 548 modules. Direct checks of the three entry points with warnings treated as errors used cached dependency artifacts.

In the preceding combined check, all 470 local modules selected for `FiveStable` matched the dimension-five source tree. Their pre-existing build artifacts passed the bounded helper's cache checks. The eleven common compiled modules were byte-identical between the two builds. [WithFive.lean](WithFive.lean) was checked in a combined mirror with warnings treated as errors. Its eight kernel assertions passed. This used the dimension-five cache and did not replay the entire dimension-five proof from source. The [switching wrapper](WithSwitching.lean) passed three kernel assertions in a separate 71-module dependency closure after rebuilding the molecular path dependencies. The three printed endpoints from the first wrapper and `six_switching` from the second reported exactly `propext`, `Classical.choice` and `Quot.sound`.

For a combined source checkout, copy the new `ZakharovSix*.lean` files alongside the upstream `FiveStable.lean` and place `WithFive.lean` there as `ZakharovSixWithFive.lean`. For the third target include the chemistry sources for `UniversalPathLoop` and its dependencies, and copy `WithSwitching.lean` as `ZakharovSixWithSwitching.lean`. In a scratch checkout include the files in its Git index, since the bounded helper selects tracked modules. Inspect the plan first. With the pinned dependencies ready, the three focused targets can be selected together.

```sh
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.ZakharovSix \
  --module TetraStereo.Combinatorics.ZakharovSixWithFive \
  --module TetraStereo.Combinatorics.ZakharovSixWithSwitching
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  python3 -B tools/build_lean_project_bounded.py \
  --module TetraStereo.Combinatorics.ZakharovSix \
  --module TetraStereo.Combinatorics.ZakharovSixWithFive \
  --module TetraStereo.Combinatorics.ZakharovSixWithSwitching
```
