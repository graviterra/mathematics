# What an optimal reading must forget

**TetraStereo research note · December 2026**

For a spatial loop of four unit rods, let $M$ and $m$ be the longer and shorter **squared** diagonal lengths. Allow cyclic permutations and reversal of the joints as well as proper motions. The two numbers identify the shape. If one reading has gain at most one and error at most 1.5, every optimal continuous invariant reading is $c+M$ or $c-M$. In particular, **no optimizer distinguishes any two shapes with a common longer diagonal**.

[Illustrated manuscript source](what-an-optimal-reading-must-forget.tex) · [Optimizer theorem](lean/TetraStereo/Combinatorics/UniversalMolJointRenameOptimum.lean) · [Exact replay law](lean/TetraStereo/Combinatorics/UniversalMolJointRenameLaw.lean) · [Isotope switch](lean/TetraStereo/Combinatorics/UniversalMolJointRenameGraphFourTransition.lean)

## Precisely what is being optimized?

A valid pose has distinct vertices and disjoint opposite edges. Set $A=\|p_0-p_2\|^2$, $B=\|p_1-p_3\|^2$, $M=\max(A,B)$ and $m=\min(A,B)$. The range is $0<m\le M$ and $M+m\le4$. Let $P(a,b)$ have vertices $(x,0,z),(0,y,0),(-x,0,z),(0,-y,0)$, where $x=\sqrt a/2$, $y=\sqrt b/2$, $z=\sqrt{4-a-b}/2$.

A reading $f$ must be continuous on all valid poses. The gain cap $L>0$ requires

$$
|f(P(a,b))-f(P(c,d))|\le L\max(|a-c|,|b-d|)
$$

for all positive pairs with sums at most four, in either order. Two poses can give the same report under additive error at most $\delta$ if their readings differ by at most $2\delta$. The loss is the supremum of $\max(|\Delta M|,|\Delta m|)$ over such pairs.

The minimum loss on real poses is $\min(4,\max(2,2\delta/L))$ for $\delta\ge0$. At positive error the same holds when testing only poses with algebraic coordinates, or only replayable poses. Replayability here means algebraic squared distances, in any Cartesian frame. On the rising segment $L\le\delta<2L$ every invariant optimizer has the form $c\pm LM$ **on all valid poses**, even when tested only on the algebraic coordinate subset.

## The mechanism

Set $r=2\delta/L$ in $[2,4)$. For $0<a<4-r$, the shapes $(a,a)$ and $(a+r,4-a-r)$ are at distance $r$. Moving the second shape slightly farther along the sloping edge forces their readings to differ by at least $Lr$ in the limit. Otherwise two nearby algebraic samples violate the bound. Gain gives the reverse inequality.

For each $0<x<4$, choose $a=x(4-r)/4$. Every admissible $(x,y)$ lies on a shortest path between these endpoints, at the same distance $x-a$ from the first. Equality forces the same reading for every $y$. Overlapping intervals of length $r$ then force a common slope $L$ or $-L$. Invariance extends the formula from the ordered samples to every pose.

## If the reading must identify every replay exactly

Require equality of the readings on two replayable poses exactly when the poses agree up to proper motion and cycle symmetry. The achievable upper bounds $R$ on replay loss are as follows.

| Error | Allowed bounds | Infimum attained? |
|---|---|---|
| $\delta=0$ | $R\ge0$ | Yes |
| $0<\delta<L$ | $R\ge2$ | Yes |
| $L\le\delta<2L$ | $R>2\delta/L$ | **No** |
| $\delta\ge2L$ | $R\ge4$ | Yes |

For transcendental $0<u<1$, the reading $L((1-u)M+um)$ distinguishes replay classes exactly. As $u$ tends to zero the loss approaches the positive-error optimum. On the rising segment an optimizer would collapse even algebraic samples with distinct shorter diagonals. The strict inequality follows already on the samples, without assuming invariance elsewhere.

## Move one isotope mark

The source strings `[34S]1S[33S]S1` and `[34S]1[33S]SS1` compile to identical unit-edge geometry. With opposite marks a reversal preserves both marks and changes the sign of $V=\det(p_1-p_0,p_2-p_0,p_3-p_0)$. With adjacent marks only the identity remains. Two continuous readings classify valid real poses in either case. If the readings must extend continuously to all collision limits, the sharp counts become **two for opposite marks and three for adjacent marks**. The model assigns no sulfur energetics or experimental observability.

## Lean theorem map

| Argument | Definitions and statements |
|---|---|
| Geometry | [`joint`](lean/TetraStereo/Combinatorics/UniversalMolJointSourceFour.lean), [`volume_law`](lean/TetraStereo/Combinatorics/UniversalMolJointSourceStrip.lean), [`sorted_iff`, `sorted_range`](lean/TetraStereo/Combinatorics/UniversalMolJointSquareFold.lean) |
| Replay domains | [`replays_iff`](lean/TetraStereo/Combinatorics/UniversalMolJointRoot.lean), [`approximate`](lean/TetraStereo/Combinatorics/UniversalMolJointSquareFoldReplay.lean), [`representative`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameArchive.lean) |
| Diameter | [`lower_bound`](lean/TetraStereo/Combinatorics/UniversalMolJointSquareFoldWidth.lean), [`Gain`, `unlabelled`](lean/TetraStereo/Combinatorics/UniversalMolJointSquareFoldNoise.lean), [`replay_unlabelled`](lean/TetraStereo/Combinatorics/UniversalMolJointSquareFoldReplayNoise.lean) |
| Rigidity | [`saturated_boundary`, `all_slices`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameAttainRigidity.lean), [`affine_sample`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameAttainAffine.lean), [`affine_iff`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameAttainClass.lean), [`optimum`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameOptimum.lean) |
| Exact identification | [`separates_blend`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameBlend.lean), [`tilt`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameUpper.lean), [`unattained`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameAttain.lean), [`sharp`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameMinimax.lean), [`minimax`, `perfect`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameLaw.lean) |
| Isotope positions | [`compiled`, `exact_moves`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameGraphFour.lean), [`opposite`, `adjacent`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameGraphFourMeaning.lean), [`isotope_positions`, `diagonal_fibers`](lean/TetraStereo/Combinatorics/UniversalMolJointRenameGraphFourTransition.lean), [`pair_exact`, `no_pair`, `triple_exact`](lean/TetraStereo/Combinatorics/UniversalMolJointSquareDimension.lean) |

## Precedents

The topological lower bound is the triangle case of [Bajmóczy and Bárány, Theorem 1](https://www.renyi.hu/~barany/cikkek/2.pdf). [Gournay, Definition 1.1](https://arxiv.org/abs/0711.3081) treats continuous small-fibre maps to polyhedra. [Krieg, Novak, Plaskota and Ullrich, Theorem 7 and Remark 8](https://doi.org/10.1007/s00041-026-10249-z) give the noisy indistinguishability scale and a lower bound on recovery error. [Cohen, DeVore, Petrova and Wojtaszczyk](https://arxiv.org/abs/2009.09907) study stable encoders and decoders. Here the target is a line and the loss is an ambiguity diameter before decoding. The extra step is the classification of all invariant optimizers and the resulting unattainability under exact replay identification.

[Kapovich and Millson](https://www.math.ucdavis.edu/~kapovich/EPR/KM_96.pdf) study polygon spaces modulo proper motions. [Blanc and Shvalb](https://arxiv.org/abs/2207.08173) study quotients by linkage automorphisms. [Cremer and Pople](https://doi.org/10.1021/ja00839a011) describe ring puckering. The present task includes in-plane changes as well. This comparison makes no historical priority claim.

Related notes · [One base for every ring](one-base-for-every-ring.md)
