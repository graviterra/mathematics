# Recovering the operations from the laws

**Theorem.** Work with the paths and finite mass-one linear structure in [Ulam.ai, Definitions 2.1, 2.6, 3.2, 4.1 and 5.2](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=4). Suppose admissible paths have been assigned filtrations. Assume (O2), the prescribed Gaussian law on every comonotone pair. For (O5) assume also the following part of (A2) on disjoint supports. For every pair of unary constructibles from those supports, the dimension of their intersection is the product of their dimensions. Then

* (O4) positive scaling and both parts of (O6) lift follow from (O2) alone.
* Given (O2), disjoint addition (O5) is equivalent to zero covariance for all disjoint pairs. The stated independence suffices. See Section 5 for the equivalence.

Here a unary constructible is an arity-one space generated from the steps on the indicated support and zero by the permitted operations. For the proof it suffices to test the finite lattice expressions in steps used below. No joint Gaussian assumption for incomparable paths is used. This is a written argument about the proposed axioms. It does not construct an assignment satisfying its hypotheses. The two operations on paths and on filtrations have different definitions, so these conclusions include existence of the required midpoints.

For context, [Cornut, *On Harder–Narasimhan filtrations and their compatibility with tensor products*](https://www.numdam.org/articles/10.5802/cml.49/) treats the geometry of filtrations for finite-length modular lattices. We give the metric argument here because continuous dimension can have infinite length. We use the valuated lattice, rank continuity, separation and two-flag probability formula of Ulam.ai, Lemmas 2.2, 2.7, 2.8 and Proposition 2.9. In particular $d(X,Y)^2$ is the expectation of the squared difference under the joint law specified by the intersection ranks of two flags.

## 1. Interpolation in the rank lattice

For finite flags $X,Y$, index their steps by increasing subspace, with cell weights $x_i,y_j$ in decreasing order. Include the initial zero subspace and final whole space. The two chains split in a common basis of the underlying vector space. For example choose complements of the sum of the two preceding rectangles in each intersection $X_i\cap Y_j$, successively along the grid. Modularity or induction over the rows shows that the rectangular spaces are direct sums of the corresponding cells. Arbitrary complements need not be distinguished. Only sums of rectangles corresponding to order ideals will be measured. Those spaces form a distributive lattice and have ranks given by sums of cell masses under the two-flag law.

For $0\le t\le1$ assign the weight $(1-t)x_i+t y_j$ to cell $(i,j)$. Its upper cuts are order ideals and define a distinguished finite flag $M_t$. For a distinguished subspace $U$ put $f(I)=\dim(U\cap V_I)$ for the space of an ideal. This function is supermodular since the intersection with $U$ preserves meets and the sum of the two intersections is contained in the intersection with the sum.

Add cells in decreasing order of interpolated weight, breaking ties by any order extending the grid order. Charge cell $c$ the increase $b_c$ in $f$ when it is added. For every ideal $I$,
$$
 \sum_{c\in I} b_c\ge f(I).
$$
Indeed restrict the addition order to $I$. At each step the restricted set of predecessors is contained in the original one. By supermodularity the increment cannot increase upon restriction. There is equality on the original prefixes and on the whole grid.

For a finite flag $X$, let $D_X(U)$ be the sum of its weights with multiplicities given by rank increases in its intersections with $U$. Summation by parts over the levels, using the common total mass $\dim U$ for the possibly negative lowest weight, gives
$$
 D_{M_t}(U)=\sum_c b_c((1-t)x_i+t y_j)
 \ge (1-t)D_X(U)+tD_Y(U).
$$
There is equality for the whole space. Summing by parts again over any finite test flag $P$ gives
$\langle P,M_t\rangle\ge(1-t)\langle P,X\rangle+t\langle P,Y\rangle$.
The three flags $X,Y,M_t$ have the indicated joint cell law, so the usual squared-norm identity yields
$$
 d(P,M_t)^2\le(1-t)d(P,X)^2+t d(P,Y)^2-t(1-t)d(X,Y)^2. \tag{1}
$$
The triangle inequality follows by dropping the left side and optimizing over $t$ (take $t=d(P,X)/(d(P,X)+d(P,Y))$ when the denominator is nonzero, with endpoints obtained by limits).

For arbitrary flags define the step of $M_t$ at $a$ as
$$
 \bigwedge_{n\ge1}
 \bigvee_{\substack{i,j\in\mathbb Q\\(1-t)i+tj>a-1/n}}
             (X^i\cap Y^j).
$$
Its rank is the upper-tail probability of $(1-t)X+tY$ in the two-flag law. Indeed every finite ideal has the required rank, finite subunions increase to the indicated countable join, and the decreasing outer limit includes boundary atoms. The same calculation gives the joint ranks of any two upper ideals on this grid, including real thresholds on either input. Finite unions use the two-chain splitting. For successive limits, intersection with a fixed space changes rank by at most the rank difference between nested approximants, by modularity. Thus no distributivity over unrelated infinite joins is being assumed. This gives the two endpoint limits, left continuity by nestedness and strict rank, and finite second moment.

Round each real score down on a grid of mesh $1/n$ and clip to $[-n,n]$. The finite flags so obtained converge in pairwise squared distances to the original pairwise distances by the two-flag law and mean-square convergence. Hence the triangle inequality holds on all flags. The interpolants of the rounded pair converge to $M_t$ in distance by the same grid law, because both cuts are upper ideals of the original pair. Apply the triangle inequality to pass (1) to arbitrary flags including any test flag. Thus $M_{1/2}$ is the midpoint in Definition 2.6. We write $X\boxplus Y=2M_{1/2}$, with scores added on the grid.

Two useful consequences follow. An isometric image of a Euclidean segment is this interpolation, by testing (1) against the image of the point at fraction $t$. Also distance between two affinely parametrized geodesics is convex. For two segments from the same starting point, apply (1) first with the other interpolant as test, and again to bound its distance to the first endpoint of interest. The terms in the two segment lengths cancel, leaving at most $t^2$ times the squared distance between the final endpoints. For different starts, insert the segment joining the first start to the second end and apply the triangle inequality.

## 2. Why lifts are isometries

On any one chain of partitions, the assignment is an isometry for quantile distance in $L^2$ by (O2). That includes zero and radial segments, so (O4) follows. Equivalently the joint law along a positive ray has perfectly proportional coordinates. Thus the pointwise sum of two quantiles in a common chain maps to the sum of the corresponding filtrations, by taking the midpoint and scaling by two. Adding a nonnegative constant is the first identity in (O6).

Fix any two paths supported on $I$. Shift their jump times by a common $s\in\mathbb R$, including negative shifts. Each shifted family is a complete affine geodesic because it stays on its original chain and distances there are quantile distances. The path with constant quantile $s$ is comonotone with each family. Its two distances to them are the original two norms. Hence the distance between the shifted paths in the target is a convex function on the entire real line bounded above by the sum of these norms. It must be constant. This proves the second identity of (O6). Zero-entropy supports contribute only the zero flag.

## 3. The orthogonal product of two supports

Let $X,X'$ be images on the first support and $Y,Y'$ on the disjoint second support. Then
$$
 d(X\boxplus Y,X'\boxplus Y')^2
 =d(X,X')^2+d(Y,Y')^2. \tag{2}
$$
We prove this without assuming any common basis for four flags.

First use finite roundings. For the first two-chain grid let $R$ be a rectangular space and $R^-$ the sum of its two immediate predecessor rectangles, using zero at missing predecessors. Use $S,S^-$ for the second grid. Consider the product grid of four indices with rectangles $R\cap S$. In any order adding predecessors first, the rank contributed by such a rectangle is at most
$$
 \dim(R\cap S)-\dim\big((R^-\cap S)+(R\cap S^-)\big)
 =(\dim R-\dim R^-)(\dim S-\dim S^-).
$$
To justify containment in the previous span, intersection with $S$ distributes over sums of first-support spaces by the rank identity for disjoint supports applied to both spaces, their sum and intersection, as in [the pencil proof](PENCILS.md). The displayed equality uses that same hypothesis on the four rectangles. All upper bounds add to one. The actual increments also add to one since the last rectangle is the whole space. Each bound is therefore exact.

Every order ideal can be placed first. Thus the rank of its span is its product probability. The meet of two such spans contains the span of their ideal intersection, and modularity with their union shows the ranks agree. This gives the product law for the two sums. Squared differences average to the right side of (2) since the two score differences are independent and centred **in the limit**. Rounding need not preserve centering, but the extra product of means tends to zero by mean-square convergence. Section 1 gives convergence of the two grid sums and their distances, proving (2).

## 4. Synchronizing the time intervals

For disjoint supports $I,J$, the chain of $x+y$ on $I\cup J$ is the product of their chains at each time by Proposition 3.5. Subdivide the real axis at every jump in either chain and at zero. Ignore the two constant unbounded ends. Each interval with its constant partition contributes its length times an elementary quantile.

* Above zero this is $+1$ on the initial entropy interval up to the partition entropy, zero elsewhere.
* Below zero it is $-1$ on the terminal entropy interval beyond that entropy, zero elsewhere.

These formulas follow by measuring, for each entropy level, the time it survives above zero or the time it has already been lost below zero. Endpoint choices affect only null sets. For a negative elementary layer the chain is discrete through time $-1$, equal to the indicated partition through zero and trivial afterwards. The positive layer is the ordinary indicator. The elementary product layer is exactly the path sum of the two corresponding elementary layers of the same sign.

Write $A,B,C$ for the three image flags of one elementary layer on the first, second and product supports. On the joint support the first and second elementary layers are each comonotone with the product layer. For a positive interval the extensions use the trivial partition on the unused block. For a negative interval they use the discrete partition there. In both cases the product quantile covers each extended nonzero interval, with matching sign. Its squared norm is the sum of their squared norms. Therefore
$$
 \langle A,C\rangle=\|A\|^2,\quad
 \langle B,C\rangle=\|B\|^2,\quad
 \|C\|^2=\|A\|^2+\|B\|^2.
$$
Moreover $\langle A,B\rangle=0$ by the disjoint rank law and centering. Direct expansion gives $d(C/2,A)=d(C/2,B)=d(A,B)/2$. By (1) the midpoint is forced, so $C=A\boxplus B$.

Finally take the convex combination of the elementary layers weighted by their lengths divided by total length. The elementary quantiles on each support lie in one chain cone, as do those on the product support. A nonnegative combination stays in that cone, since quantiles are decreasing step functions with breakpoints in the same chain. On the product of the two separate cones the map sending a pair to the sum of its two images is an isometry by (2) and (O2). On the joint cone the original assignment is an isometry by (O2). Both maps therefore preserve interpolation. Combining the paired layers in exactly the same order on both sides gives identical image flags by the elementary result. Rescale by the total length, using the homogeneity of grid addition and (O4). If total length vanishes all paths are zero. This proves (O5) for arbitrary jump times.

## Consequence for the search

In the presence of the stated independence law, checking (O2) on the full path system also settles (O4)–(O6). Conversely, failure of the common line sum in the independent examples is a certificate that the prescribed nested laws cannot all hold there. The argument leaves equivariance, pair Gaussianity away from chains, replication, arithmetic comparison and the construction of the chain laws themselves to be established separately.

## 5. A sharper equivalence using only pairings

In fact under (O2), **(O5) is equivalent to zero pairing for every disjoint pair of paths**. One does not need the four-flag grid for this sharper statement. It remains useful for (2). In the reverse direction, the squared norm of the grid sum is the sum of the two squared norms plus twice the pairing. The path norm is additive in squares on disjoint supports by Proposition 3.5. Thus (O5) forces zero pairing.

For sufficiency, (1) and the exact squared-norm identity for the grid interpolant imply that the pairing with any fixed flag is concave along interpolations. In particular
$$
 \langle P,X\boxplus Y\rangle\ge\langle P,X\rangle+\langle P,Y\rangle.
$$
The elementary-layer proof of Section 4 used only zero pairing in addition to (O2), so write the three corresponding flags as $A_i,B_i,C_i=A_i\boxplus B_i$. Write $A,B,C$ for the three path images and $l_i$ for their synchronized interval lengths. Interpolation within a chain and homogeneity give
$$
 \langle A,C\rangle
 \ge\sum_i l_i\langle A,C_i\rangle
 \ge\sum_i l_i(\langle A,A_i\rangle+\langle A,B_i\rangle)
 =\|A\|^2 .
$$
Here $A$ and each $B_i$ are disjointly supported, and the $A_i$ quantiles sum with their lengths to the original quantile. The same argument gives $\langle B,C\rangle\ge\|B\|^2$. Since $\|C\|^2=\|A\|^2+\|B\|^2=d(A,B)^2$, the distances from $C/2$ to $A,B$ are each at most $d(A,B)/2$. Testing (1) against $C/2$ proves the equality in (O5).

### Quantifying the failed signed model

Let $A,B$ be orthogonal with squared norms $a,b$, and let $C$ be a proposed sum of squared norm $a+b$. Apply (1) with $t=1/2$ and test against $C/2$. It yields
$$
 d(A\boxplus B,C)^2\le 2\big[(a-\langle A,C\rangle)+(b-\langle B,C\rangle)\big].
$$
The [signed construction](SIGNED.md) realizes equality for two point indicators and their plane. Its loss in each covariance is $\tfrac37(1-\sqrt{2/3})\log 2$ and the squared addition error is four times that. Thus the constant in this general estimate cannot be decreased. The [Lean module](lean/TetraStereo/Combinatorics/AbsoluteGrid.lean) checks the scalar inequality, the local rank inequalities for grids, the exhaustion of cell bounds and the bounded convex function lemma. The full arguments in Sections 1–5 are written proofs.
