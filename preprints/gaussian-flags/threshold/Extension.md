# Extending from equal blocks to every threshold

**Written reduction.** Consider all finite supports of the product in [*Shtukas over Spec Z*, §§3–5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11). Fix one rational model for **uniform paths**, meaning paths all of whose partitions have equal-sized blocks at each time. Assume the restrictions of (O1)–(O7) and (A2), including all disjoint replications and the exact rational matrix tests. We allow replacing the ambient realization while preserving every finite construction rank on the original paths.

For partitions $P,Q$ write $d(P,Q)$ for the distance of their positive unit-time flags and

$$
 V(P,Q)=H(P\mid Q)+H(Q\mid P)
$$

for variation of information. This is the entropy of the joint observation minus the individual entropy, summed over the two choices of individual. Use one fixed logarithm base and the corresponding time normalization.

**Extension criterion.** Such a uniform model extends in matrix ranks to all paths with (O1)–(O7), (A2) and (A3) **if and only if** for every pair of equal-block partitions on a common finite support with the **same number of blocks**,

$$
                   d(P,Q)^2\le 2V(P,Q). \tag{1}
$$

It even suffices that for each fixed alphabet size $D$ and every such sequence on $D^n$ outcomes,

$$
 V(P_n,Q_n)=O(\sqrt n)\ \Longrightarrow\ d(P_n,Q_n)^2=o(n). \tag{2}
$$

The joint partition can be nonuniform. Neither test refers to an unknown flag of a nonuniform partition. All finite construction ranks of any extension are uniquely determined. This says nothing about the local arithmetic lattices and comparison axioms (A4)–(A6).

The hypothesis of a coherent model on **all** uniform supports is substantial. The [eight-point model](../conditional-grid/Uniform.md) alone does not provide one. Additional necessary tests appear in [the conditional law](Geometry.md).

## 1. Necessity and equal counts

Pass through the positive flag of the joint partition. By the common-chain axiom the two squared edge lengths are $H(Q\mid P)$ and $H(P\mid Q)$. The triangle inequality gives (1). In particular a full extension obeys (1) on arbitrary partitions. Clearly (1) implies (2).

There is no loss in requiring equal counts in the tests. On two independent copies compare $(P,Q')$ with $(Q,P')$, primes denoting the second copy. Their numbers of blocks agree. The variation doubles by product entropy. Their squared distance also doubles. Here is the rank argument for that assertion.

Two flags on each support have a common splitting on each finite grid of cuts. Use the grid cells, indexed in decreasing score order in each coordinate. Product rectangles are intersections of the two lifted rectangles, with product ranks by (A2). Finite unions of upper rectangles also have their classical product-law ranks. To verify this, for upper sets $J,K$ in the two grids write $U_J,W_K$ for their spaces. Intersection with $W_K$ preserves sums and intersections of first-block spaces, by (A2) and the dimension formula applied also to their sum and intersection. The same holds with blocks reversed.

More explicitly, in a product upper set let $K_e$ be the second-block fibers over first-grid cells $e$, nested by inclusion for comparable cells ($e\le f$ implies $K_e\subseteq K_f$). In a descending linear extension add $U_{\ge e}\cap W_{K_e}$. Its intersection with the preceding sum is precisely $U_{>e}\cap W_{K_e}$. Containment in the earlier first-block prefix gives one inclusion by the first grid's distributivity. The other follows from monotonicity of the fibers and the just-proved distribution over sums. Thus the increments are first-cell mass times second-fiber mass. Taking monotone limits gives this rule for the cuts of the two flag sums, by the upper-rectangle sum formula in [the interpolation proof](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-independence/REDUCTION.md). The joint score law is the independent convolution of the two pair laws. Centering eliminates the cross term in the squared distance. For (2) use alphabet $D^2$. Thus either test implies its unrestricted-count version for uniform partitions.

## 2. Code an entire chain in one order

Fix a support of size $D\ge2$. Use $n$ copies and order their $D^n$ outcomes so every cell of every product partition $P^n$ in the chain is an interval. Recursively ordering children inside parents does this. For each $P$ replace $P^n$ by consecutive equal bins with count

$$
 D^k,\qquad k=\left\lfloor n H(P)/\log D\right\rfloor .
$$

These approximations $U$ form a nested chain in the same order, with the extremes exact. For a cell of size $l$ and bin width $h=D^{n-k}$ the number of bins met is at most $2+l/h$. Its logarithm is at most $\log 3+(\log l-\log h)_+$. Put $I=-\log\Pr(P)$, meaning the information of the random cell of one copy. Then $\log l-\log h=k\log D-\sum I_j$. It follows that

$$
 H(U\mid P^n)\le\log 3+\sqrt{n\operatorname{Var}(I)},\qquad
 V(U,P^n)\le2\log 3+2\sqrt{n\operatorname{Var}(I)}+\log D.
$$

The first inequality uses the support-size bound on conditional entropy and Cauchy–Schwarz. The second uses the entropy chain rule and the rounding error. [Lean checks the finite cell and scalar estimates](lean/TetraStereo/Combinatorics/EqualBins.lean). No typical cell is discarded. For the one-outcome case take the zero path.

A code uses the indicated partitions at the original jump times divided by $\sqrt n$. We may use **any** nested uniform substitutes with the same bound in order of magnitude. In particular a path that was already uniform can use the unaltered product. The variation between two choices at each level is $O(\sqrt n)$ by the conditional entropy triangle inequality. On a larger support both are compared after appending the forgotten coordinates at positive times and the discrete ones at nonpositive times. This extension leaves the variation at each time unchanged.

By (2) the corresponding elementary positive flags at scaled unit time have distance $o(1)$. This controls arbitrary signed paths. On a fixed support the path flag is the sum of the earliest loss time times the full-support score, using the signed opposite for a negative time, and nonnegative multiples of the positive flags at each subsequent interval. This is the quantile decomposition on a single chain. The chain law and uniqueness of the metric midpoint identify its flag sum, including repeated times. For a common list of time values the signed initial term is identical. The midpoint contraction bound, or successive use of the triangle inequality and the CAT(0) inequality, bounds the distance of the two sums by the sum of the corresponding weighted distances. Hence it tends to zero.

At threshold $a$ the rank distance between cuts is at most the marginal mass in $[a-\epsilon,a+\epsilon]$ plus $d^2/\epsilon^2$, by the two-flag probability law. The variances converge by the coded entropy profiles. If the limit is positive this proves convergence at every threshold, with order $O(n^{-1/6})$ under (1) by choosing $\epsilon=n^{-1/6}$. If the path is zero, use the identically zero code. In comparisons with a zero path, use only codes with literal zero after recombination. The codes from chains and disjoint copies have this property since zero norm of the sum on disjoint supports forces each constituent to be zero.

## 3. A rank limit represented by actual vector spaces

Take a free ultrafilter over the copy counts. For each finite arity take sequences of distinguished subspaces from the given linear structure and identify two sequences when the ultralimit of the symmetric rank distance is zero. Dimensions and relative dimensions are their ultralimits. All ranks in arity $a$ lie in $[0,a]$. Linear images, inverse images, sums and intersections pass to the quotient since each is nonexpanding in one variable at a time by modularity and the image dimension formula. Thus finite identities of these operations pass to the quotient. Order is tested by zero directed distance. Strictness and the finite dimension identities follow immediately.

The quotient is complete. From a Cauchy sequence choose a subsequence with successive distances strictly below $2^{-j}$. At stage $n$ take the last member of its longest initial segment of length at most $n$ where the stage distances satisfy the same bounds. Every fixed segment qualifies on an ultrafilter-large set. Summing the tail bounds gives convergence in the quotient. Monotone sequences are Cauchy by the dimension formula. This proves the monotone-limit condition.

Here are details ensuring this abstract quotient can be used as an actual rational linear structure. They avoid assuming that an arbitrary distinguished subspace has a distinguished complement.

* A finite tuple of formal symbols has a type, an element of the quotient in that arity. A coherent system assigns such types to all finite lists of distinct symbols, consistent under projection and reordering. A tuple of rational linear combinations has type given by applying its matrix to a sufficiently large type. This is independent of the list used. Start with a separate tuple of symbols of each possible type, taking products across distinct tuples, and projections within a tuple.
* For any existing tuple $b$ of linear combinations whose type lies in $t(U)$, adjoin symbols $y$ for a witness with type in $U$ and $t(y)=b$. On a finite old list containing the support of $b$, impose its old type together with those two constraints, by inverse images and intersection. Projection to the old list returns exactly its old type. This follows from the identity that the projection of such a fiber product is the old type intersected with the inverse image of $t(U)$. It holds stagewise, hence in the quotient. The same construction works for any finite number of independent requests with disjoint fresh witnesses, allowing shared old variables. Forgetting a whole witness tuple leaves the other constraints unchanged. Enlarging the old list and projecting back also preserves the constrained type, since the equations use only the smaller list. Thus one may add witnesses for all requests at once, using projections to treat partial witness lists. Iterate for countably many rounds.
* Quotient the free rational vector space on all symbols by the linear combinations of type zero. These form a subspace because any joint type with both projections zero is zero. Replacing a representative by one differing by a zero-type combination leaves all tuple types unchanged. Interpret $U$ by tuples of type contained in $U$. This is a vector subspace, using projection into the product for two such tuples and then addition. Intersections and inverse images are immediate. Images hold by the witness step and sums are images of products. Order is reflected because the initial tuple of type $U$ tests its containment in any other type.

This realizes the quotient faithfully. The relabeling action on the distinguished lattices is enough for the morphism definition of the source.

## 4. Checking the path axioms

At each stage identify the countable coordinate set with $n$ disjoint copies of itself, preserving alphabet sizes. A finite relabeling acts identically on each of these $n$ copies, giving an exact group action. A cut of a general path is the class of its coded cuts. The comparison in Section 2 proves that the choice of chain order, common support and admissible approximations has no effect. It also proves equivariance under this action. Real scalings use scaled versions of the same codes.

For a common chain, code both paths using one outcome order. In the scaled covariance integral the entropy levels divided by $n$ converge to the original levels, so (O2) follows. For any pair, the centered Gaussian laws in the uniform model have bounded covariances. Their ultralimit is the Gaussian with the limiting covariance matrix. Nonzero marginals have no threshold atoms, even in a singular pair. The zero case uses literal constant cuts. This proves (O3), and monotonicity and the marginal ranks give left continuity, endpoint limits and the required integrability.

Codes on disjoint supports may be chosen separately. Their product is an admissible approximation of the summed path because variations add on independent products. Their disjoint elementary cuts have product ranks at every stage. More generally every pair of finite disjoint matrix constructions has the exact box identity by (A2) at every stage. Their limiting ranks therefore satisfy (A2), also after metric closure. Disjoint sums and the shift identities follow from (O2) and the disjoint zero covariance by [the metric reduction](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-independence/REDUCTION.md). This proves (O5) and (O6) against the entire limiting lattice.

For (O7) use the given datum on the $n$-copy supports. Its relabelings are the diagonal copies and its fixed replication numbers $q_j$ do not depend on $n$. First code each input column on each source block. The replicated product of those codes is a valid uniform approximation of the target column. At every level its variation is at most the sum of the finitely many individual variations, with the fixed time rescalings applied. This is still $O(\sqrt n)$. Thus the two limiting column tests can be computed from exactly the stagewise replication identity. No approximation to statistical independence is substituted for that identity.

Restrict in all arities to the metric closure of the generated constructions for (A3). Closure under all finite operations follows from rank continuity, and monotone limits remain inside. The midpoint is still a midpoint against every test in the restriction.

## 5. Preservation and uniqueness

For uniform inputs one can choose their exact normalized products. By (O7) with one common support, every column-image rank is unchanged. This also determines any finite construction rank. Introduce variables belonging to individual cuts or to the full space, subject to rational linear equations, using witnesses for images and sums. The dimension of the solution space is the total dimension of the coordinate domains minus a column-image rank. Projecting onto the outputs subtracts the dimension of the same system with those outputs set to zero. Each of these tests is a finite column test, with the full space represented by the zero path at threshold zero. Hence the new model agrees with the original uniform model in all these ranks.

Finally, inside any full extension, compare the true normalized products of arbitrary paths with the uniform codes. The true products have exactly the desired ranks by replication. The uniform code ranks converge to them by (1) on all partitions, the cut estimate of Section 2 and continuity of finite operations. Consequently the ordinary limits exist and are independent of both the extension and the ultrafilter. This last argument uses (1) only after the existence proof, so (2) suffices for the entire criterion.

**Remaining task.** Construct a coherent uniform model satisfying the test. This is a reduction of the explicit construction problem. It does not infer such a model from individually consistent small-support examples.
