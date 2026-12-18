# One equation for the 29 independent cycles

Take three bits. The seven nonempty parities are the nonzero vectors of the three-dimensional binary space. We can describe all the bits by any three linearly independent readings. There are 28 unordered choices, called frames. Each frame has three ways to set aside one coordinate and keep a plane. Conversely each division of the space into a plane and an outside point belongs to three frames. The connected incidence graph has 84 edges and 56 vertices, hence 29 independent cycles.

Two difficulties are logically separate. When we transport marks along different paths through this graph, do they agree exactly? When we add the scores of the readings in a frame, how much does that total change with the frame? We solve the compatibility test for the local data below. We reduce the numerical objective to ranks of two projected matrices. Finding a sequence of admissible matrices with vanishing objective remains open.

## The finite search

In the [signed finite problem](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/nested-geometry/CRITERION.md) every frame comes with its dual frame. In a common rational basis, the three positive scores are independent, centered and of variance one. The negative scores are their negatives. A higher threshold takes the span of fewer basis vectors. The singleton flags have to agree across all occurrences of the same binary label. A plane of six signed marks and the two marks on its outside axis have to satisfy the exact product rule for all rational matrix constructions (A2). Write $D$ for the largest mean squared distance between two frame totals on the same side, allowing both sides. Distances use a splitting of the two flags being compared. We ask if the infimum is zero.

It suffices to search for the following finite data. All operators are rational, and multiplication on vectors acts from right to left.

1. Start with one simultaneous splitting with scores $(a,b,c)$ and $(-a,-b,-c)$ on axes $x,y,z$ and their duals. The three positive scores have the product of one symmetric finite law. Use the variance normalization above.
2. Take involutions $S,T,X$. The first two permute the signed axes by swapping $y,z$ and $x,y$, respectively. Require $(ST)^3=(SX)^3=I$. The proposed shear $X$ fixes the upper flags of $a,b,-a,-c$. These are exactly the four unchanged marks for the label change $z\mapsto z+y$ and its dual.
3. The six signed plane flags of $b,c,-b,-c$ and the images under $X$ of $c,-b$ act on one tensor factor. The flags of $a,-a$ act on the other. This requires a factorization of the **marked subspaces**. Equivalently one may impose exact (A2) on this division by the [marked multiplicity proof](../four-directions/RESEARCH.md#1-a-separate-tensor-decomposition-for-each-division).
4. Take a rational invertible map $K$ interchanging the two polarities and swapping the last two axes, thus sending the signed coordinate flags of $(a,b,c)$ to those of $(-a,-c,-b)$ and conversely. Require $KXK^{-1}=X$ and $KTK^{-1}=STS$.

There is just one further compatibility equation:

$$
\boxed{(XT)^4=I}.
$$

Equivalently, $X$ commutes with $TXT$. These two changes add different coordinates to the same coordinate. Conjugation by $K$ supplies the other orientation, $(XSTS)^4=I$. The latter commutes changes with the same added coordinate. These are **exact** equalities. We never replace them by small rank errors.

Let $H$ denote the positive total of the last two coordinates and put $\eta=d^2(H,XH)$. For such data we obtain a full signed model with

$$
\eta\le D\le 9\eta.
$$

Conversely every finite model can be replaced by one of this form without increasing $D$. Thus the existence of a sequence with $\eta\to0$ in this search is equivalent to the original vanishing-defect question. The reduction concerns existence and allows dimension growth.

## Why one relation works

Write $s,t,x$ for the letters $S,T,X$. On ordered frames they swap positions 2 and 3, swap 1 and 2, and add position 2 to position 3. Append a letter on the right to update a frame. The definitions and certificates are in [OneWord.lean](lean/TetraStereo/Combinatorics/OneWord.lean).

* With the involutions and the two local order-three relations, consistency of **all** products on the 168 ordered bases is equivalent to a single additional identity
  $$
  L=X T X S T S X T S X S T X T S=I .
  $$
  This is the lift of a ten-edge loop, with five changes in planes. The Lean proof gives names to all 168 bases. It verifies each generator transition by extending the known transitions using cyclic rotations of the relations. Induction on words proves sufficiency in every group. The separate [incidence certificate](OCTAGONS.md) works even with different transition maps on different edges.
* The two order-four relations need not force $L=I$. They do force $L^2=I$ and commutation of $L$ with all three generators. Lean checks four explicit word reductions, using the local laws and both order-four relations.
* Following the word from the right shows that $L$ fixes the first positive and last negative marks using only the visible local changes. By centrality and permutation of the axes it fixes the other four too. It therefore fixes **all** their translates.
* Replace each generator $U$ by $LU$. Every even relation survives. The length-15 product becomes $L^{15}L=I$. Lean proves that every word acts on each of the six original marks exactly as before. The resulting operators represent the binary group, although the original operators need not. This distinction lets us change coordinates without changing a single score cut.

Here is the descent from ordered bases to the seven labels. For the first positive axis its binary stabilizer is generated by changes of basis on the other two axes and adding the first to either of them. These changes are generated by $S,X$ and the appropriate permutation conjugates of $X$. They all fix the first positive mark by the local rules. Indeed modulo the first axis the change is an arbitrary invertible two-by-two binary matrix, then two independent lifts account for the additions. Dually the stabilizer of the first negative label acts on its kernel and may add either kernel coordinate to the first point. The same generators in the corresponding positions fix that negative mark. This proves that transporting either mark is well defined. Permutations identify the other initial marks with the required translates.

Transport of the initial splitting gives the frame laws everywhere. Transport of the specified division gives exact matrix independence for every division. All marks in each plane are accounted for by the four initial plane marks and two images. A tensor decomposition of marked spaces is carried along by a single common isomorphism. We do not need the corrected operators to act only on a plane factor. In particular the argument does not make the [literal tensor-cube assumption](TENSOR-RIGIDITY.md).

Adding the common outside mark leaves the pair comparison unchanged by tensor separation. All positive elementary frame moves have the same cost by relabelling. Their negative counterparts have the same cost by the specified action of $K$ on the last two coordinates and its commutation with $X$. The elementary frame graph has diameter three, with distance layer sizes $1,6,18,3$ by [finite enumeration](../four-directions/replay.log). The flag triangle inequality gives the claimed factor nine.

## Why this loses no candidates

Connectedness of the opposite pairs implies a common marginal for the positives. For example any two distinct points admit a common functional taking value one on both. Its negative score has the reflection of both positive laws. If needed, tensor a stage with its polarity-swapped copy and add scores divided by $\sqrt2$. This makes the marginal symmetric. Products of the two separate tensor decompositions still separate each plane from its spectator. In tensor splittings the centered comparison errors add independently, so the mean squares average.

Now take a **direct sum** over the 336 changes of labels in the binary group extended by polarity. This is possible after symmetrizing the law. All summands have identical joint score laws in any specified frame. For each division separately the integer bin multiplicities of the common marginal can be reduced to the same primitive list. The [finite splitting theorem](../four-directions/RESEARCH.md#1-a-separate-tensor-decomposition-for-each-division) therefore writes each summand as a marked plane tensored with the same marked outside space. A direct sum over the plane factors preserves this tensor form. This is why merely averaging unrelated inputs without matching their marginals would not suffice.

Translation of summand indices gives literal operators for every label change. Use the usual polarity on the binary coordinates, acting by inverse transpose on the relabellings. Compose it with $S$ to obtain $K$. Costs average on direct sums. The resulting dimension is at most $336N^2$ for a starting dimension $N$, or $336N$ if the law was symmetric.

In this enlargement one can even arrange $S,X$ to act purely on the plane. Their order-six subgroup preserves the outside labels and acts freely on the summand indices. Choose the factorization on one summand of each orbit and transport it to the other five. The outside factor is then unchanged on every move in this subgroup. The permutation $T$ need not be an ordinary tensor flip in these coordinates.

## The two projected matrices

Take $N$ columns of the initial splitting, denoted by a basis matrix $B$. Give column $i$ the weight $w_i=b_i+c_i$. Define

$$
M_+=(I+X)B,\qquad M_-=(I-X)B.
$$

For a column matrix $M$ let $W(M)$ be the largest weight of a basis of its column span. Greedy descending selection computes it. Let $\epsilon$ be the mean absolute difference of $H$ and $XH$ in their two-flag splitting. Then

$$
\boxed{\epsilon=\frac{2}{N}
\left(W(M_+)+W(M_-)-\sum_i w_i\right)}.
$$

Indeed for the cut $A$ spanned by any weight prefix, $(I+X)A$ and $(I-X)A$ sum directly to $A+XA$. This is [the checked rank identity](lean/TetraStereo/Combinatorics/PlaneLoss.lean). Subtract $\dim A$ to count the lost dimensions. Twice this loss is the symmetric rank distance. Summing with the gaps between successive weights gives the formula. A constant shift of weights cancels because the two full ranks sum to $N$.

Consequently we can minimize the absolute objective for fixed marks using two separate greedy basis tests in the [linear program](../four-directions/RESEARCH.md#3-the-general-search-can-use-one-linear-program-per-geometry). For that program use a **unit mean absolute** singleton score, symmetric and ordered. If $\epsilon\le 1/2$ is positive, the [adaptive regrading](REPAIR.md) yields variance-one scores with $\eta^3\le6912\epsilon^2$. It preserves the singleton order and exact independence. A zero absolute error can use any positive upper bound in that argument. Conversely a variance-one solution with small $D$ can be independently replicated first. The singleton laws approach a standard normal, their mean absolute values stay bounded away from zero and the absolute error is at most the square root of the corresponding mean square before renormalization. This proves the equivalence of the zero-infimum tests. It gives a target for a search over geometries, not an optimizer over them.

[An explicit solution of the equation](MODEL.md) has $\eta=D=1/2$. The [orbit bound](SQUARES.md) shows how far a successful sequence has to depart from a natural extension of that model.
