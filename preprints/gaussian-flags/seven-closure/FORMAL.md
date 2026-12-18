# What Lean verifies about the seven readings

Three binary coordinates have seven nonzero linear readings. Can two paths to the last reading agree at every threshold while separate groups of coordinates remain independent, even after rational matrix operations?

The key point in the Lean proof is that **the same subspaces satisfy all three tests below**. Start at [`model`](lean/TetraStereo/Combinatorics/SevenModel.lean#L7111). Fix an ultrafilter on the natural numbers containing the tails. For each binary basis, weight vector and threshold, this definition returns an actual rational subspace. Each basis indexes a summand of the regular representation of the binary general linear group.

| Test on that family | Checked conclusion |
|---|---|
| [Two paths](lean/TetraStereo/Combinatorics/SevenModel.lean#L7213) | `model_TG` proves that the image of the seventh cut under the swap equals the original seventh cut for every real threshold. The starting cut uses the first coordinate. The two maps come from the swap and shear matrices. |
| [Joint Gaussian ranks](lean/TetraStereo/Combinatorics/SevenModel.lean#L7134) | `model_rank` gives the rank of the intersection of any nonempty finite family of cuts admitting a common binary frame. It allows independently chosen representatives, ties, zero weights and both signs. |
| [Exact independence](lean/TetraStereo/Combinatorics/SevenModel.lean#L7244) | `model_product` proves that the rank of the array space is the product of the two ranks. It applies in any binary frame to a two-coordinate plane and the remaining coordinate. The plane inputs can each use a different invertible two-by-two binary change of basis. |

[The two-flag theorem](lean/TetraStereo/Combinatorics/SevenModel.lean#L7293) removes the common-frame assumption for every pair. It finds a frame and a permutation of the second weight list that work for all thresholds. In those coordinates the exact finite score covariance at every positive slot count is the dot product of the paired weights. The proof uses [simultaneous adaptation](lean/TetraStereo/Combinatorics/SevenModel.lean#L3062) and [invariance under changing representatives](lean/TetraStereo/Combinatorics/SevenModel.lean#L7115). An arbitrary larger family may lack a common frame.

## Why independence survives changing coordinates

A plane cut acts identically on each outside bit string. A cut on the remaining coordinate keeps or discards a whole plane at once. The proof [splits the exterior tensor action](lean/TetraStereo/Combinatorics/SevenModel.lean#L6896), [counts across all summands](lean/TetraStereo/Combinatorics/SevenModel.lean#L5090) and [transfers the calculation to the model](lean/TetraStereo/Combinatorics/SevenModel.lean#L7223). These identities allow different plane cuts to use incompatible bases inside the plane.

The two tests are finite expressions built from cuts, zero, full space, sums, intersections, rational matrix images and inverse images. The outside input list is finite. On arrays the first expression constrains columns and the second constrains rows. [Evaluation on tuples](lean/TetraStereo/Combinatorics/SevenModel.lean#L4662) and the [array proof](lean/TetraStereo/Combinatorics/SevenModel.lean#L4787) connect the finite calculations to rational subspaces. [Rank uniqueness](lean/TetraStereo/Combinatorics/SevenModel.lean#L4834) uses coverage of the stage subgroups and eventual growth of the normalizing size.

## How to audit the proof

1. [Rational realization](lean/TetraStereo/Combinatorics/SevenModel.lean#L215) makes division by every fixed nonzero integer invertible in the quotient. [Lifted subgroups](lean/TetraStereo/Combinatorics/SevenModel.lean#L305) are rational subspaces.
2. [Completeness](lean/TetraStereo/Combinatorics/SevenModel.lean#L814), [rank-nullity](lean/TetraStereo/Combinatorics/SevenModel.lean#L1039) and [strict dimension](lean/TetraStereo/Combinatorics/SevenModel.lean#L1103) are proved for the rank geometry under the stated data hypotheses.
3. [Lift invariance](lean/TetraStereo/Combinatorics/SevenModel.lean#L2904) handles reordered weights. The [group action](lean/TetraStereo/Combinatorics/SevenModel.lean#L7128) carries cuts to their relabelled cuts.
4. [Gaussian mass](lean/TetraStereo/Combinatorics/SevenModel.lean#L6311) is specified by a supremum of inner grid masses built from normalized Gaussian intervals. The [limit theorem](lean/TetraStereo/Combinatorics/SevenModel.lean#L6373) treats simultaneous linear inequalities. [Regular ranks](lean/TetraStereo/Combinatorics/SevenModel.lean#L6692) put the answer on the same ambient space as the group action.

## Scope

[The written proof](SEVEN.md) goes further. Lean checks addition of finite scores, monotonicity of threshold cuts, joint rank limits and finite covariance. The passage to the intrinsic continuous flag sum and the metric midpoint argument in §4 remain written arguments. The Gaussian mass calculation uses the explicit grid definition above. This package does not prove a separate identification with a named Mathlib multivariate Gaussian measure. The higher-dimensional extensions, replication, rigidity and shear examples have their own stated evidence.

The result concerns binary linear readings. It leaves finite-dimensional rational approximation and the additional axioms for an absolute shtuka open.

[Replay instructions](README.md#verification) · [Kernel log](evidence/lean.log) · [Finite checks](evidence/finite.log)
