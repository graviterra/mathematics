# One gate and two median readings

**Graviterra · Research with ChatGPT Astra · 19 December 2026**

How do we give every equal-sized grouping of a finite experiment a Gaussian reading, so that different ways of labeling the same experiment always agree?

**We specify one coherent rational model.** In its binary construction the only special symmetry test on sums is a three-bit experiment, run in two signs. Flip the third bit only if the first two are both one. Compare the upper half of the total score before and after that flip. Require overlap $1/2$ for each sign. These two equations force the entire signed totals to agree under every permutation on every finite cube.

The two equations operate **inside one global system** of signed bit readings with relabeling, exact matrix independence and replication on disjoint blocks. A three-bit example alone cannot supply that system.

[Read the construction](Construction.md) · [How ranks are selected](Selection.md) · [Where existence enters](Consistency.md) · [Every finite alphabet](Alphabets.md) · [Lean replay](evidence/kernel.log)

## What supplies the model?

We order finite tests, take the first surviving binary boxes for their ranks, and pass to the limit. The procedure queries no external ranks. A [released existence theorem](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/GaussianGeometryExistence/Diophantine/BinaryGaussianModel.lean#L8-L10) and its [representation step](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/CentralLimitModels/NonemptyRepresentedGaussianModelOfSeed.lean#L15-L18) ensure that the search always has survivors. The [consistency proof](Consistency.md) uses the represented system before its replication upgrade. This is an external mathematical dependency. We have no independent elementary proof of that input or effective stopping rule for the rank search.

The result concerns (O1)–(O7), (A2) and (A3) in [*Shtukas over Spec Z*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11). We do not construct the local arithmetic data (A4)–(A6) for this selected model, prove uniqueness among all models, or obtain finite-dimensional rational approximations.

## An exact prediction

Use loss times $1,1,-\sqrt2$ on three bits. In a product chart the resulting reading is $Z_1+Z_2-\sqrt2 Z_3$ for independent standard normals. Its variance is four and its correlation with $Z_1$ is $1/2$. Its median cut $U$ and the first bit's median cut $V$ have intersection rank $1/3$ by the angle formula. The controlled flip keeps this signed path fixed because it preserves the two-bit prefix and the full negative total.

Form the space $A$ of pairs with $u\in U$, $v\in V$ and $u+v\in U$. This is $U\times(U\cap V)$, of rank $1/2+1/3=5/6$. Repeat on three fresh bits to obtain $A'$. Requiring every column of a two-by-two matrix to belong to $A$ and every row to belong to $A'$ gives rank **$25/36$** by exact independence. This value follows from the laws without running the infinite search.

## Verification

| Local Lean module | Checked implication |
|---|---|
| [BorrowedBit](lean/TetraStereo/Combinatorics/BorrowedBit.lean) | Controlled flips with any number of controls from a three-bit gate and complements, restoring the borrowed bit |
| [TwoMedians](lean/TetraStereo/Combinatorics/TwoMedians.lean) | The two overlaps imply preservation under the controlled flips, given the angle laws, transport, action and product-chart identities |
| [RankBranch](lean/TetraStereo/Combinatorics/RankBranch.lean) | Stabilization, consistency and minimality of prefixes in a finitely feasible binary search |
| [RankLimit](lean/TetraStereo/Combinatorics/RankLimit.lean) | Cut-error balancing, convergence, the tail estimate and exact box multiplication from the stated bounds |

The table specifies the kernel boundary. The rank presentation, its feasibility, Gaussian and grid arguments, generation by cube edges and passage to all alphabets are written proofs. We inspected the pinned upstream source without rebuilding it.

[Download the four-module replay and notes](reproduction.zip). After extracting, use a prepared [Stereolib](https://github.com/graviterra/stereolib-lean) checkout with matching dependencies. Each target runs separately with an aggregate 4 GiB cap and swap disabled. The first command below checks the extracted files. The second checks the plans. The third runs them and replays the kernels.

~~~sh
sha256sum -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
~~~
