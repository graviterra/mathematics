# Finite rational stages have a positive defect

For the uniform mean gap see [the three-pair argument](GAP.md). This note retains the separate proof for a single anchor.
**Theorem.** In the finite signed seven-reading model, even before imposing exact matrix independence, the largest squared distance $D$ between same-polarity frame totals satisfies

$$
D\ \ge\ \frac{49}{16}\left(1-\sqrt{\frac{3\sqrt 2}{3+\sqrt 2}}\right)^2
\ >\ \frac{1}{1024}.
$$

It suffices to compare all pairs of positive frame totals. In particular finite rational vector spaces with exact matrix independence cannot drive this defect to zero. The argument works over the reals. It makes no assertion of this kind for finite rings or for general rank limits.

We use the [finite signed model](../nested-geometry/CRITERION.md). Every binary basis has a rational splitting displaying independent centered unit-variance positive scores and their negatives on the dual basis. In fact pairwise uncorrelatedness within this splitting suffices. Higher scores give smaller cuts. The normalized rank inner product of any two flags averages the product of their scores in a splitting of the pair. The squared distance averages the squared difference there. All these dimensions persist on extension of scalars to the reals.

## An ordinary inner product that dominates the rank pairing

For each real invertible $g$ move **all** flags by $g$. With the Euclidean metric on the underlying real space of dimension $n$, represent a flag $P$ by a symmetric operator $S_P$ giving its levels on the orthogonal successive complements of its cuts after this move. On operators use the inner product $\langle A,B\rangle=\operatorname{tr}(A^{\mathsf{T}} B)/n$.

For increasing distinct scores $r_1<\dots<r_m$ and cuts $U_i=P(r_i)$,
$$
S_P=r_1 I+\sum_{i=2}^m(r_i-r_{i-1})\Pi_{gU_i}
$$
where $\Pi$ denotes orthogonal projection. The trace of a product of two orthogonal projections is at least the dimension of the intersection. Indeed it is the sum of squared projected norms over an orthonormal basis of the first subspace, which can start with a basis of the intersection. Expanding the two operators, the only terms that depend on the relative position have positive coefficients. All the constant and one-cut terms agree with their rank counterparts. Therefore
$$
\langle S_P,S_Q\rangle\ge \langle P,Q\rangle_{\rm rank},
\qquad
\|S_P\|^2=\|P\|_{\rm rank}^2,
\qquad
\|S_P-S_Q\|^2\le d(P,Q)^2.
$$
We never identify the operator of a sum flag with the sum of its operators.

## Balancing all fourteen operators

For any subspace $U$ let $v_U(g)$ be the volume of the image under $g$ of an orthonormal basis of $U$. Define
$$
F_P(g)=r_1\log|\det g|+\sum_{i=2}^m(r_i-r_{i-1})\log v_{U_i}(g).
$$
For a symmetric matrix $H$ the derivative along $(I+tH)g$ at $0$ equals $\operatorname{tr}(H S_P)$. Indeed, the ratio of volumes for $U$ is the square root of the Gram determinant of $(I+tH)Q$, with $Q$ an orthonormal frame in $gU$. Its log derivative is $\operatorname{tr}(Q^{\mathsf{T}} H Q)=\operatorname{tr}(H\Pi_{gU})$, including the full space.

Suppose $p$ is a binary point and $u$ a binary functional with $u(p)=1$. Complete $p$ by a basis of $\ker u$. In this frame the positive flag $P_p$ and the negative flag $N_u$ have opposite scores in the same splitting. For every positive-side jump from $r_{i-1}$ to $r_i$, the negative cut at $-r_{i-1}$ is a complementary subspace $W_i$ to $U_i$. The corresponding negative jump is the same size. Thus
$$
F_{P_p}(g)+F_{N_u}(g)=
\sum_{i=2}^m(r_i-r_{i-1})\log\frac{v_{U_i}(g)v_{W_i}(g)}{|\det g|}.
$$
Each fraction has a fixed strictly positive lower bound, the absolute determinant obtained by concatenating the original orthonormal bases of the complementary subspaces. This follows by computing the volume of their concatenated images and bounding it by the product of the two volumes. Summing over all $u(p)=1$ counts each flag four times. Consequently the sum $F$ of the fourteen individual functions is bounded below.

Minimize
$$
F(g)+\eta\log(\|g\|_F^2+\|g^{-1}\|_F^2)
$$
for $\eta>0$, using the ordinary Frobenius norm. Sublevel sets bound both matrix norms and hence are compact in the general linear group. Along $(I+tH)g$ the log term has derivative of absolute value at most $2\|H\|_F$ by Cauchy–Schwarz applied to the velocities $Hg,-g^{-1}H$. At a minimizer choose $H$ to be the sum of all fourteen operators. Stationarity gives $\|H\|_F^2\le 2\eta\|H\|_F$. Passing to a convergent subsequence of the bounded operators as $\eta$ tends to zero therefore makes their sum exactly zero. We include the finitely many frame total operators in this subsequence. Only the inequalities on the limiting operators are needed.

## Two incompatible demands on the mean

Let $A,B$ be the means of the limiting positive and negative singleton operators. Then $A+B=0$. Put $a=\|A\|^2=\|B\|^2$. Center the two families by subtracting their means, obtaining $x_p,y_u$. Their respective sums of squared norms are $7(1-a)$. For $u(p)=0$ the two corresponding flags occur on different axes of a common frame, so the inner product of their operators is nonnegative. Summing over the 21 incident pairs gives
$$
21a\le \sum_p\left\langle x_p,\sum_{u(p)=0} y_u\right\rangle.
$$
In the incidence matrix every column has three ones and two distinct columns overlap once. Hence the sum of the squared norms of the inner sums is twice the sum of squared norms of the $y_u$, since these vectors sum to zero. Cauchy–Schwarz now gives $21a\le 7\sqrt 2(1-a)$, or $a\le\sqrt 2/(3+\sqrt 2)$.

For any one positive frame total let $T$ be its limiting operator. Its squared norm is three. Its operator inner product with each of its three singleton operators is at least one by rank pairing. For any of the four remaining points choose another positive frame containing that point. Its total operator differs from $T$ in norm by at most $\sqrt D$, so its singleton pairs with $T$ at least as highly as $1-\sqrt D$. Averaging gives
$$
1-\tfrac47\sqrt D\le\langle T,A\rangle\le\sqrt{3a}.
$$
Combining the two bounds proves the theorem.
