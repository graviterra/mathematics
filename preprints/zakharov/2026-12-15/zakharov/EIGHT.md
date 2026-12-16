# The nineteen-label tetrahedron

[Twenty-label comparison](TWENTY.md) · [Input models](solid/FILTER.md) · [Lean entry point](../lean/TetraStereo/Combinatorics/LiftZNComplete.lean)

This is the eighth three-dimensional model in the list, named `model7` in Lean. It has twenty integer sites with four nonnegative barycentric coordinates adding to three. We study nineteen labels placed on these sites. Several labels may occupy a site.

## Which site populations survive?

The same line and plane tests as in the twenty-label proof apply. Write $v_i$ for the weight at $3e_i$, $o_i$ for the weight at $O_i=\mathbf 1-e_i$ and $x_{ij}$ for the weight at $X_{ij}=2e_i+e_j$. Each weight is at most two. The four coordinates are sorted by $3o_i+v_i$, with ties permitted. The four planes on which one coordinate is zero each contain at most nine labels. Summing these four bounds counts each vertex three times, each edge site twice and each center once. Hence

$$
38+\sum_i v_i-\sum_i o_i\le 36.
$$

The [column search](../lean/TetraStereo/Combinatorics/LiftZNKeys.lean) uses this inequality before considering the twelve edge weights. At each step the maximum weight still available in the other columns gives a lower bound on the column being chosen. The [formal reduction](../lean/TetraStereo/Combinatorics/LiftZNFour.lean) justifies that pruning and the exact remaining weight for the last column. The [partition proof](../lean/TetraStereo/Combinatorics/LiftZNBranches.lean) reconstructs the sorted four-digit search domain from independent batches.

The result is a list of [**588 distinct codes**](../lean/TetraStereo/Combinatorics/LiftZNTest.lean) that covers the allowed populations. It can include several orderings of one geometric population in tied coordinates. This count makes no assertion about realizability or inequivalence.

## Recovering missing affine values

The four face centers give an affine basis, but a face center can now be empty. The [support check](../lean/TetraStereo/Combinatorics/LiftZNDecode.lean) proves that whenever $O_i$ is absent, there are complementary indices $j,k,l$ for which $O_k,O_l,X_{kj},X_{lj}$ are occupied. For every affine scalar reading $r$ we have

$$
r(O_i)=r(X_{kj})+r(O_k)-r(O_l).
$$

$$
2r(O_i)=r(X_{kj})+r(X_{lj}).
$$

The first expression is integral. The second puts the value between zero and three. These properties hold together, even when more than one center is absent. The [anchor proof](../lean/TetraStereo/Combinatorics/LiftZNAnchor.lean) also shows that the sum of three readings equal to three at every label remains three at each reconstructed center.

The four center values determine the reading at any site $p$ by summing $(1-p_i)r(O_i)$. A support mask records the occupied sites. A second mask records where a proposed reading would be outside the allowed interval. The masks must be disjoint. [Checking the masks](../lean/TetraStereo/Combinatorics/LiftZNRows.lean) reduces the 256 candidate center vectors to a list of **36 nonconstant candidates**. For any pair of readings, the third is their residual to three. There are [90 ordered pairs](../lean/TetraStereo/Combinatorics/LiftZNPairs.lean) in the list whose residual is also in it. This gives $588 × 90 = 52{,}920$ cases in the [projection check](../lean/TetraStereo/Combinatorics/LiftZNProjections.lean). In each case the three readings must avoid the forbidden sites on the same support before the output code is needed.

## Reading the table by integer multiplication

An ordered pair of readings selects one of ten positions in the output table for each occupied site. Position $j$ contributes $5^j$ per label to the table code. Call this contribution $c_i$ at site $i$ and let $w_i$ be its population. Then the [code identity](../lean/TetraStereo/Combinatorics/LiftZNPrice.lean) is

$$
\text{code}=\sum_{i=0}^{19} w_i c_i.
$$

To check many such products, encode the weights in forward order and the contributions in reverse order at radix $B=2^{30}$. The digit at position nineteen of their product is exactly the required sum. The [integer proof](../lean/TetraStereo/Combinatorics/LiftZNMultiply.lean) bounds the remainder from the lower positions and proves the absence of a carry. The table bound supplies the upper bound on the digit itself.

The [index](../lean/TetraStereo/Combinatorics/LiftZNIndex.lean) checks each successful lookup against the original input batches. This requires no assumption that its binary search partitions are correct. A misplaced partition can only make the finite check fail. The [projection proof](../lean/TetraStereo/Combinatorics/LiftZNMatrix.lean) connects the finite calculation to exact table membership. The [geometric proof](../lean/TetraStereo/Combinatorics/LiftZNProof.lean) connects that calculation to the original affine coordinates and all nineteen labels.
