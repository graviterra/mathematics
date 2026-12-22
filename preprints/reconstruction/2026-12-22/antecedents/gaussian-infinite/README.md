# What the angles miss

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

[Research note](../pdf/question-four.pdf) · [Source](../pdf/question-four.tex) · [Replay](evidence/replay.log) · [Theorem audit](evidence/axioms.txt)

This successor to the 27-module Gaussian flag package has its own source snapshot. It leaves the earlier proofs and evidence in place.

## The main results

The [two-list theorem](TetraStereo/Gaussian/Axioms.lean) fixes two sequences in one object. All distinct pairs in their union have independent standard Gaussian profiles, including every cross-pair. The same-index formula is the upper tail at the maximum of the thresholds. For each exponent strictly between one and the square root of two, take the first N cuts at that exponent times the square root of the natural log of N. The two ranks converge to zero and one respectively.

The [single-list theorem](TetraStereo/Gaussian/EveryLimit.lean) fixes one list with every possible subsequential rank limit in the unit interval at every exponent in that range. The list comes before both quantifiers. For comparison, the second moment of the number of hits forces any classical union with the same pair masses to converge to one.

Both theorems concern ranks of finite prefixes. They use no infinite lattice operation.

## What the kernel takes as input

[Definition 4.1](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11) is used through the coordinate presentation below. Sections 7–10 prove the identification in prose. The starting object in Lean is `World` with `Restrictions`. The package does not import the separate ArithmeticProofFramework project or construct a field object. Logical axiom reports do not remove the hypotheses inside theorem types.

* [Indicator](TetraStereo/Gaussian/Indicator.lean) defines word partitions, computes their entropy, and obtains the nested laws from the comparable-pair covariance formula in two coordinate systems. The ambient Gaussian measures with their standard defining tails are inputs.
* [Published](TetraStereo/Gaussian/Published.lean) uses modular rank, the order maps of (O1), antitone cuts and (O2) for weighted indicators. Its optional `fresh_of_a2` gives a separate arithmetic specialization.
* [Axioms](TetraStereo/Gaussian/Axioms.lean) adds (O1) on reserve swaps, (O2) on comparable positive, reversed and joint coordinates, and (O4) for dilation. The map for each swap fixes every disjoint old mark. The joint coordinate records the two reports alone. The cross-sign comparison uses the combined support. The opposite-sign comparison of one coordinate uses its own support.
* [Coordinates](TetraStereo/Gaussian/Coordinates.lean), [Separator](TetraStereo/Gaussian/Separator.lean), [Signed](TetraStereo/Gaussian/Signed.lean), [Variance](TetraStereo/Gaussian/Variance.lean) and [Field](TetraStereo/Gaussian/Field.lean) give the product of a fresh cut with disjoint finite joins. The main theorem does not assume the product law, arithmetic axiom (A2), a simultaneous splitting or a limit estimate.
* [Blocks](TetraStereo/Gaussian/Blocks.lean), [Fragment](TetraStereo/Gaussian/Fragment.lean) and [Infinite](TetraStereo/Gaussian/Infinite.lean) give the schedule, exact pair laws, finite rank bounds and limits. [Mix](TetraStereo/Gaussian/Mix.lean) controls the cost of earlier choices. [Spectrum](TetraStereo/Gaussian/Spectrum.lean) uses the quartic run schedule, tail decay and the first crossing of a level to prove the full interval result.

## What is proved about Question 4

| Result | Scope of the Lean proof |
| --- | --- |
| [Midpoint sums](TetraStereo/Gaussian/Tree.lean) | Superadditivity, the lower bounds and strict excess from the cone axioms and joint leaf pairings. The converse also uses subadditivity and nonpositive pairing at additive nodes. |
| [Centroid obstruction](TetraStereo/Gaussian/Centroid.lean) | Exact distance identity and exclusion of every real inner product space given the squared distances and a positive entropy gap. |
| [Coin medians](TetraStereo/Gaussian/CoinCut.lean) | Tercile witnesses, rank estimates and distributivity defect. Apply `World.median` to `one_cut R`. |
| [Parity height](TetraStereo/Gaussian/Compare.lean) | Strict unshifted integral comparison. The endpoint `World.strict` in Published uses the coordinate data without any product axiom. |
| [Rational orbit](TetraStereo/Gaussian/Binary.lean) | Uniform proper marginals, positivity, parity moment, invertible rational maps and preservation of summation. Negative entries in inverse maps are allowed. |

The paper supplies the entropy interpretation and the application to [Question 4](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=55). The recorded-selector proof, strict ordering of parameters, all-shifts inequality, continuous interval of limiting heights and the growing-list height estimates are written mathematics. The last estimates are in [The span and the union](../pdf/residue-window.pdf), Section 5.2. The companion [Context and heights](../pdf/context-and-heights.pdf) gives the disjoint-list argument.

The negative result concerns Euclidean placement preserving pair heights and recovery from evaluations of the joint probability tensor. It leaves open more elaborate encodings. The higher-dimensional mean-width theorem for spectral spaces is [prior work](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex). The module Width contains auxiliary algebra only. Fourier records a separate rational tensor equivalence.

## Replaying

Use a prepared TetraStereo checkout with the pinned Lean and mathlib cache, the bounded helper and working user systemd scopes. From the checkout root, set `bundle` to the extracted package directory and run

```bash
bundle=output/gaussian-infinite
read -r -a modules < "$bundle/modules.txt"
bash "$bundle/replay.sh" . "${modules[@]}"
bash "$bundle/replay.sh" . --run "${modules[@]}"
```

The first command using the helper prints the exact plan. The second checks the plan again, then runs the bounded helper and Lean's `leanchecker -v` separately for each listed module. The aggregate scope has a 5 GiB memory limit and zero swap. Only declarations in the selected modules are replayed against their imports. This is Lean's own kernel checker. The mathlib cache is reused.

[Source hashes](evidence/sources.sha256) identify the inputs. The replay checks for missing local imports, unexpected logical axioms, proof placeholders, mismatches between logged and requested checks, and changes to the copied source files.

