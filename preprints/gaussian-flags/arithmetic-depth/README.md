# Seven readings cannot agree arbitrarily closely in finite rational geometry

**Graviterra · Research with ChatGPT Astra · 18 December 2026**

Start with three coin flips. There are seven ways to ask about the parity of a nonempty selection of the flips. There are 28 ways to pick three of these questions that together recover all three flips. If we put the same information into a different set of questions, can we keep the same total score?

For the [finite signed flag model](../nested-geometry/CRITERION.md), **there is an irreducible error**. This conclusion holds in every finite dimension over the rationals or reals. Even the average squared difference over the 84 elementary changes of positive frame exceeds **3/140** when each reading has variance one. The proof works under weaker assumptions than exact independence. It uses the opposite signed readings and pairwise zero covariance inside each frame.

[**Read the proof**](GAP.md) · [**Kernel-checked theorem**](lean/TetraStereo/Combinatorics/FanoGap.lean#L1393) · [**Reproduction archive**](https://github.com/graviterra/mathematics/raw/main/preprints/gaussian-flags/arithmetic-depth/reproduction.zip) · [**Fresh replay**](fresh-replay.log)

## Why the answer changes with the geometry

The [construction over finite rings](../seven-closure/DIGITS.md) uses a length measure in place of vector-space dimension. Repeated multiplication by two eventually kills a term at every finite stage. The limit permits division by each fixed nonzero integer and satisfies the Gaussian and independence laws.

In a finite rational vector space we can move all the subspaces by a single invertible matrix. Their intersection dimensions stay the same. Orthogonal projections in the new metric give ordinary Euclidean vectors whose squared distances are bounded by the flag costs. The opposite pairs let us choose a metric where the fourteen singleton vectors nearly sum to zero. Now two requirements conflict. The incidence pattern limits how large the mean of the seven positive vectors can be. Agreement of the three pair totals on each line requires a larger mean.

This resolves the finite rational approximation question for **exact signed frame splittings at each stage**. The [rational example](../four-directions/FOUR.md) has worst error $1/2$. The exact infimum between the [lower bound](GAP.md) and $1/2$ is unknown. The proof does not exclude other infinite rank geometries, relaxations of exact signed opposition, or all approximations in other senses. It makes no general claim about absolute shtukas.

## Other results in this package

* [The metric and a single frame](MOMENT.md) give a shorter argument with a weaker constant.
* [Movement at a chosen scale](SCALE.md) bounds the rank needed in a band of score differences. It allows an arbitrary triangular completion outside that band.
* [Extension layers](LAYER.md) quantify the obstruction for a fixed line of the binary plane using exact matrix independence.
* [Coding a reading inside a layer](LIFT.md) gives a finite information bound for selected quotients. The [uniform theorem](GAP.md) supersedes the hypothetical vanishing-error scenario in the full model.

## Kernel replay

The theorem `Graviterra.SignedRank.complementaryGap` starts from finite real subspace data, complementary bases and their orthonormal factorizations. It derives a strict lower bound on the mean rank cost. The [translation from binary frames](GAP.md#5-translation-to-lean) is a written proof, including the common spectator, transport of all cuts, existence of the chosen bases and the identity matching their projection sum to the two means. The analytical steps inside the theorem are kernel-checked. The auxiliary notes also include written arguments beyond their Lean lemmas.

| Module | Checked scope |
|---|---|
| [FanoGap](lean/TetraStereo/Combinatorics/FanoGap.lean) | [Volume derivative](lean/TetraStereo/Combinatorics/FanoGap.lean#L419), [balance](lean/TetraStereo/Combinatorics/FanoGap.lean#L630), [inverse curve](lean/TetraStereo/Combinatorics/FanoGap.lean#L663), [projection contraction](lean/TetraStereo/Combinatorics/FanoGap.lean#L960), [incidence and mean cost](lean/TetraStereo/Combinatorics/FanoGap.lean#L1130), [combined result](lean/TetraStereo/Combinatorics/FanoGap.lean#L1393) |
| [MomentRate](lean/TetraStereo/Combinatorics/MomentRate.lean) | Scalar single-frame obstruction |
| [ScaleRank](lean/TetraStereo/Combinatorics/ScaleRank.lean) | Finite triangular rank, commutator, compression and movement bounds |
| [LayerFlow](lean/TetraStereo/Combinatorics/LayerFlow.lean) | Transport through one layer with explicit rank losses |
| [LayerBudget](lean/TetraStereo/Combinatorics/LayerBudget.lean) | Weighted summation and scalar Gaussian estimate from the listed integral bounds |
| [LayerGrade](lean/TetraStereo/Combinatorics/LayerGrade.lean) | Monotonicity of the comparison cost under grading |
| [LayerCode](lean/TetraStereo/Combinatorics/LayerCode.lean) | Residual code, clipped comparison and scalar rate estimates |

Run the following in this directory or in a fresh extraction of the archive. Use a prepared Stereolib checkout matching the pinned Lean 4.28.0 and Mathlib versions, with the cached dependencies, the bounded helper and a working systemd user memory controller.

```bash
sha256sum -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
```

The first replay command inspects the module plans. Execution checks one module at a time in a 4 GiB aggregate scope with swap disabled, then replays it through the kernel checker. The [first log](evidence/lean.log) is included inside the archive. The [fresh extraction log](fresh-replay.log) is stored beside it. Links to other research directories resolve in the repository.
