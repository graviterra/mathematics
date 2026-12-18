# A direct variance proof by four swaps

This proves the exchange step in [the sector theorem](SECTORS.md) without a Fourier expansion. The score may depend on the positions in a prescribed internal flag, including when the weights within that list are correlated.

Use the first two sections of that theorem. In each group of four quotient maps choose the **partition** from [the pivot lemma](lean/TetraStereo/Combinatorics/FrameCover.lean), before extending to bases of the images. Call the assigned positions private for their comparison. They are among the pivots, so none of their positions appears on the other side after the two shear limits. The choice for point $p$ and frame $C$ is made once for all possible replacements $q$.

Pair all used positions with unused ones as in section 3 of the sector proof. Write $S$ for swapping all pairs and $A,B$ for swapping just the private pairs of the left and right lists, respectively. Write $F,G$ for the two scores after cancellation, and put

$$
U=F-F\circ S,\quad V=G-G\circ S,\quad
\kappa_p=\mathbb E[F(F\circ S)],\quad \kappa_q=\mathbb E[G(G\circ S)].
$$

These are permutations on the finite weighted sample space, displayed with repeated atoms according to weight multiplicity. Positions outside a given list and its replacements do not enter that score. Extra conditioning data in [the unequal-size argument](TRIM.md) are invariant under the swaps. Crossed lists use disjoint positions and therefore have zero cross expectation. It follows that

$$
\mathbb E(U-V)^2=2\big(\mathbb E(F-G)^2-\kappa_p-\kappa_q\big).
$$

Let $c(H,A)=\mathbb E(H-H\circ A)^2$. The two differences $U-U\circ A$ and $V-V\circ B$ are orthogonal. Indeed $A$ fixes $V$, commutes with $B$, and negates the first difference. Also $B$ fixes $U$. Projecting $U-V$ onto the two orthogonal differences gives

$$
c(U,A)+c(V,B)\le 4\mathbb E(U-V)^2.
$$

For example the inner product with the first difference is half its squared norm. Thus the two charges $c(U,A)/8$ and $c(V,B)/8$ plus $\kappa_p+\kappa_q$ are at most the original comparison error.

For fixed $p$ put all four private swaps in reference coordinates with the same partner for each position. This preserves each cost by permutation invariance. The swaps commute and multiply to the full swap on the reference list and its partners. That product negates $U$. For commuting involutions $P,Q$ the square identity

$$
c(U,P)+c(U,Q)-c(U,PQ)
=\tfrac12\mathbb E(U-U\circ P-U\circ Q+U\circ PQ)^2
$$

shows that the four charges sum to at least $4\mathbb E U^2/8=1-\kappa_p$.

To average, list every directed comparison with multiplicity three if there are two replacement choices and two if there are three. Thus every $(p,C)$ occurs six times, and reversal permutes this list. Form six copies of each group of four, distributing the six occurrences of each member one per copy. The average charge on the left is at least $(1-\bar\kappa)/4$, and so is that on the right. Thus $D\ge1/2+3\bar\kappa/2$. A common scoring rule gives $\bar\kappa=0$ by independence on disjoint positions. For unrelated rules, Cauchy–Schwarz gives $\kappa_p+\kappa_q\ge-D$ as in the sector proof.

[Lean](lean/TetraStereo/Combinatorics/OddExchange.lean) checks the two-charge inequality, the four-swap bound and the averaging results $1/2$ and $2/7$ from the specified exchange and row hypotheses. Its sums use counting measure. Divide costs and dot products by the sample size to obtain the normalized inputs to the averaging theorems.
