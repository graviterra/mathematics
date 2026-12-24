# Graviterra · Papers 1–3, supplementary Lean results

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · 23 December 2026

[Series](README.md) · [Formal claims](palomar/README.md) · [Kernel records](records/kernel-checks.md)

## Which ultrafilters give the quotient?

The Gaussian quotient uses any nonprincipal ultrafilter on the natural numbers. [Paper 1](exchange/source/article.tex#L79) calls it free, [Paper 2](prediction/source/article.tex#L398) calls it cofinal, and [Paper 3](probe/source/article.tex#L113) requires it to contain every tail of the positive integers. The [Lean statement](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/03-probe/Challenge.lean#L348) writes this last condition as `(u : Filter ℕ) ≤ atTop`. Lean indexes depth *N* by *N* − 1.

To see the equivalence, a nonprincipal ultrafilter contains no finite set, so it contains the complement of every finite initial segment. These complements are the tails. Conversely, an ultrafilter concentrated at a single index cannot contain the tail beginning at the next index.

## Paper 1 · Scalar exchange

The 01-exchange project adds seven comparison targets. The first is in Graviterra.Dyadic. The others are in Graviterra.Reconstruction.ExchangeData.

| Result | File under TetraStereo/Gaussian | Content |
|---|---|---|
| padic_coordinates | Coordinates | Compatible residues identify the integral and fractional models with the Mathlib 2-adic integers and field. The identifications commute with reduction and inclusion. |
| exterior_tensor | ExteriorTensor | Every finite stage is additively equivalent to the tensor power of the exterior algebra. The basis uses the stated occupancy bits. All repeated frame matrices, U and L intertwine. |
| lift_correspondence | LiftCorrespondence | Lemma 7 holds for any paired arithmetic predicates preserving rank, the primitive finite operations, addition and rational scalars. Taking the graph of an isomorphism is sufficient. One linear equivalence works in all finite arities. |
| parameter_budget | ParameterBudget | Theorem 5 holds on the whole closed extension by all ordinary graphs. A binary zero graph with one input attains equality at multiplier zero. |
| Laws.matrices | LeastExchange | The primitive rules imply rational equations, images, inverse images, products and sums. |
| LeastDiagram.unique | LeastExchange | The least closed family is unique on finite arities for the given quotient, ranks and selectors. |
| least_exchange | LeastExchange | The previous exchange result holds with the diagram characterized by its least property and ranks calibrated on every finite label. |

The supporting file LeastDiagram proves that every code is a physical report after undoing the basis permutation and threshold normalization. It derives the least property from that fact and the existing observation closure. The extension proof shows preservation passes to the closed family of arithmetic predicates invariant under each operator commuting with the ordinary scalars. The orbit hypotheses required for the projected estimate then follow.

The manuscript explicitly leaves open whether the visible field B equals the rationals and whether algebraicity over B characterizes E. No affirmative or negative answer to either question is assumed.

## Paper 2 · Fractional prediction

In 02-cutoff, RationalExperiments adds matrix_rules, matrix_experiment and matrix_bound in Graviterra.General.Reach. The first derives the contrast and decreasing-intersection conditions from the rational matrix and literal limit rules. The second gives one coordinate experiment for every rational triple B, A, L. That experiment preserves the exact input subgroup and all marked responses simultaneously. The third transfers the quantitative score bound to those experiments. The complete ranked system, arithmetic matrix pullbacks and observed matrix images are hypotheses. Onset still requires an avoiding reference.

The rate clause of `gaussian_extended` applies to every arithmetic mark preserving the observations. The proof identifies the admissible constants with those in `ScalarIteration.Controls` and proves that the infimum is attained. When the domain has zero excess, the admissibility of 1 forces the hit excess to be nonpositive. No division by zero is needed. The [Paper 2 guide](palomar/prediction.md) links the statement and its kernel checks.

The original-space orbit construction uses bijective arithmetic marks preserving the observations. The unrestricted abstract degree law allows nonbijective marks. No general mixture theorem for every additive system is claimed. The revised manuscript reflects the `gaussian_extended` comparison and the separate orbit-428 replay.

## Paper 3 · One probe

The common exterior and 2-adic interpretation is proved in 01-exchange. The decoding statement treats each central action separately. No identification across different actions is claimed.

The supplementary Lean modules were built and individually replayed by leanchecker at Lean 4.37.1 using cached prerequisites. The independent Challenge files intentionally contain statement holes. The solutions use only the standard axioms propext, Classical.choice and Quot.sound. The [verification record](records/kernel-checks.md) supplies the corresponding Comparator and complete local-module replay reports.
