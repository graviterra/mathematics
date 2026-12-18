# What Lean verifies about the seven readings

Three binary coordinates have seven nonzero linear readings. Can two paths to the last reading agree at every threshold while separate groups of coordinates remain independent, even after rational matrix operations?

The key point in the Lean proof is that **the same subspaces satisfy all five tests below**. Start at [`model`](lean/TetraStereo/Combinatorics/SevenModel.lean#L7111). Fix an ultrafilter on the natural numbers containing the tails. For each binary basis, weight vector and threshold, this definition returns an actual rational subspace. Each basis indexes a summand of the regular representation of the binary general linear group.

| Test on that family | Checked conclusion |
|---|---|
| [Two paths](lean/TetraStereo/Combinatorics/SevenModel.lean#L7213) | `model_TG` proves that the image of the seventh cut under the swap equals the original seventh cut for every real threshold. The starting cut uses the first coordinate. The two maps come from the swap and shear matrices. |
| [Joint Gaussian ranks](lean/TetraStereo/Combinatorics/SevenModel.lean#L7134) | `model_rank` gives the rank of the intersection of any nonempty finite family of cuts admitting a common binary frame. It allows independently chosen representatives, ties, zero weights and both signs. |
| [Exact independence](lean/TetraStereo/Combinatorics/SevenModel.lean#L7244) | `model_product` proves that the rank of the array space is the product of the two ranks. It applies in any binary frame to a two-coordinate plane and the remaining coordinate. The plane inputs can each use a different invertible two-by-two binary change of basis. |
| [Continuous sum](lean/TetraStereo/Combinatorics/SevenModel.lean#L7757) | For every pair, `model_sum` constructs an adapted frame in which adding the weights gives exactly the cut determined by all rational rectangles. [The cut is unique](lean/TetraStereo/Combinatorics/SevenModel.lean#L7780). |
| [Metric midpoint](lean/TetraStereo/Combinatorics/SevenDistance.lean#L928) | For any two model flags, one midpoint satisfies the integral inequality for every distinguished test filtration. It is unique at every threshold. Its double is the rectangle sum. [How the proof works](MIDPOINT.md) |

[The two-flag theorem](lean/TetraStereo/Combinatorics/SevenModel.lean#L7293) removes the common-frame assumption for every pair. It finds a frame and a permutation of the second weight list that work for all thresholds. In those coordinates the exact finite score covariance at every positive slot count is the dot product of the paired weights. The proof uses [simultaneous adaptation](lean/TetraStereo/Combinatorics/SevenModel.lean#L3062) and [invariance under changing representatives](lean/TetraStereo/Combinatorics/SevenModel.lean#L7115). An arbitrary larger family may lack a common frame.

## What determines the sum of two continuous flags?

The sum of two scores is easy to write down in coordinates. The difficulty is to recover its cuts using just the two input flags. A family of tests achieves that.

Fix a real cutoff $t$. For every positive tolerance $\delta$, consider all rational pairs $(a,b)$ with $a+b>t-\delta$. Take the intersection of the first flag at $a$ with the second at $b$. Consider every distinguished subspace that contains all those rectangles for that tolerance. A distinguished test space lies below the sum at $t$ exactly when it lies in every such upper bound, for every tolerance. This characterizes a unique cut in the distinguished lattice. It avoids taking an infinite algebraic sum in the ambient vector space.

[The formal test](lean/TetraStereo/Combinatorics/SevenModel.lean#L7575) makes no reference to the scores or the common frame. [The proof](lean/TetraStereo/Combinatorics/SevenModel.lean#L7584) has two parts.

* In a bounded window for the first score, [finitely many rational rectangles](lean/TetraStereo/Combinatorics/SevenModel.lean#L7461) cover all score pairs with sum at least $t$. [Only the two tails](lean/TetraStereo/Combinatorics/SevenModel.lean#L7549) can escape. Their ranks go to zero.
* Conversely, the sum cut at $t-\delta$ contains every rectangle for that tolerance. Left continuity recovers the inclusive cut at $t$. This also handles cancellation when the combined weights are all zero.

[The conclusion for every pair](lean/TetraStereo/Combinatorics/SevenModel.lean#L7757) uses a common frame in the proof. Its order test uses the original two flags. Taking the output itself as the test space in both directions shows that different successful choices of frame produce the same sum.

## Why independence survives changing coordinates

A plane cut acts identically on each outside bit string. A cut on the remaining coordinate keeps or discards a whole plane at once. The proof [splits the exterior tensor action](lean/TetraStereo/Combinatorics/SevenModel.lean#L6896), [counts across all summands](lean/TetraStereo/Combinatorics/SevenModel.lean#L5090) and [transfers the calculation to the model](lean/TetraStereo/Combinatorics/SevenModel.lean#L7223). These identities allow different plane cuts to use incompatible bases inside the plane.

The two tests are finite expressions built from cuts, zero, full space, sums, intersections, rational matrix images and inverse images. The outside input list is finite. On arrays the first expression constrains columns and the second constrains rows. [Evaluation on tuples](lean/TetraStereo/Combinatorics/SevenModel.lean#L4662) and the [array proof](lean/TetraStereo/Combinatorics/SevenModel.lean#L4787) connect the finite calculations to rational subspaces. [Rank uniqueness](lean/TetraStereo/Combinatorics/SevenModel.lean#L4834) uses coverage of the stage subgroups and eventual growth of the normalizing size.

## How to audit the proof

1. [Rational realization](lean/TetraStereo/Combinatorics/SevenModel.lean#L215) makes division by every fixed nonzero integer invertible in the quotient. [Lifted subgroups](lean/TetraStereo/Combinatorics/SevenModel.lean#L305) are rational subspaces.
2. [Completeness](lean/TetraStereo/Combinatorics/SevenModel.lean#L814), [rank-nullity](lean/TetraStereo/Combinatorics/SevenModel.lean#L1039) and [strict dimension](lean/TetraStereo/Combinatorics/SevenModel.lean#L1103) are proved for the rank geometry under the stated data hypotheses.
3. [Lift invariance](lean/TetraStereo/Combinatorics/SevenModel.lean#L2904) handles reordered weights. The [group action](lean/TetraStereo/Combinatorics/SevenModel.lean#L7128) carries cuts to their relabelled cuts.
4. [Gaussian mass](lean/TetraStereo/Combinatorics/SevenModel.lean#L6311) is specified by a supremum of inner grid masses built from normalized Gaussian intervals. The [limit theorem](lean/TetraStereo/Combinatorics/SevenModel.lean#L6373) treats simultaneous linear inequalities. [Regular ranks](lean/TetraStereo/Combinatorics/SevenModel.lean#L6692) put the answer on the same ambient space as the group action.

## Scope

The [midpoint proof](MIDPOINT.md) constructs a joint law for each pair it needs. The Gaussian mass calculation uses the explicit grid definition above. This package does not prove a separate identification with a named Mathlib multivariate Gaussian measure. The higher-dimensional extensions, replication, rigidity and shear examples have their own stated evidence.

The result concerns binary linear readings. It leaves finite-dimensional rational approximation and the additional axioms for an absolute shtuka open.

[Replay instructions](README.md#verification) · [Kernel log](evidence/lean.log) · [Finite checks](evidence/finite.log)

[First release and original kernel log](https://github.com/graviterra/mathematics/tree/ce9cb771de605e954323f3133a7bb86808c1a24d/preprints/gaussian-flags/seven-closure) · [First release archive](https://raw.githubusercontent.com/graviterra/mathematics/ce9cb771de605e954323f3133a7bb86808c1a24d/preprints/gaussian-flags/seven-closure/reproduction.zip)
