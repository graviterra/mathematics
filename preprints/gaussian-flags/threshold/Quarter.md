# A quarter question tests three residual flags at once

Here is a restriction on the possible arithmetic input to a larger Gaussian construction. Even if the new one-versus-three questions are allowed completely new filtrations, the **old** six partial refinements cannot keep certain common subspace ranks.

Work on four equiprobable outcomes with entropy in bits. Let $T$ be the full positive flag, $N$ the negative full flag, and $b$ the positive question asking whether one particular atom occurred. For each balanced question $i$, let $G_i$ split its half containing that atom into singletons while leaving the other half intact. These are three of the six partial refinements. Write

$$
 h=H_2(1/4)=2-\tfrac34\log_2 3>\tfrac45,\qquad
 x_i=G_i\boxplus N.
$$

The strict inequality follows from $3^5<2^8$. Write $[X,Y]$ for the rank pairing and $\boxplus$ for twice the metric midpoint. We use the [pairing and interpolation laws](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-independence/REDUCTION.md).

## A strict test inside any candidate

The chain law gives $[b,T]=[b,b]=[b,G_i]=h$, $[b,N]=-h$, and $[N,x_i]=2-3/2=1/2$. In particular $[b,x_i]\ge0$ by superadditivity. Set

$$
 S=((x_1\boxplus x_2)\boxplus(x_1\boxplus x_3))\boxplus(x_2\boxplus x_3).
$$

By superadditivity $[N,S]\ge3$ and $[b,S]\ge0$. Since $T\boxplus N=0$, also $[T,S]\le-3$. The test flag $V=T\boxplus(\tfrac25 S)$ therefore obeys

$$
 h\le[b,V],\qquad h\le\|V\|^2\le\tfrac4{25}\|S\|^2-\tfrac25 .
$$

The middle estimate is Cauchy–Schwarz with $\|b\|^2=h$. Thus **every chosen atom requires $\|S\|^2>15/2$**. [Lean proof from the flag laws](lean/TetraStereo/Combinatorics/QuarterTest.lean)

## Two atoms cannot both pass in a common subspace model

Specify the extra hypothesis precisely. The total space has dimension $4m$, with $2m$ dimensions per bit. Balanced questions have pairwise complementary spaces $U_i$ of dimension $2m$. The two partial spaces above each $U_i$ contain it, have dimension $3m$, and span the total together. The residuals are scored as negative omitted directions. In the dual their omissions are the annihilators of the partial spaces, two complementary $m$-spaces in each $U_i^\perp$. These three larger annihilators are pairwise complementary. We assume the energies of the indicated sums are computed by the subspace flag laws below, as for the binary input followed by the exterior and Gaussian construction. These are **additional** assumptions.

For the chosen atom call its three omissions $A,B,C$. Two omissions from distinct questions meet trivially. Hence their two negative scores add to the negative score on their span, using duality to describe the omitted directions. Put $P=A+B$, $Q=A+C$, $R=B+C$. Each has dimension $2m$. In the dual description the sum for $P,Q$ has two layers $P\cap Q$ and $P+Q$. Pair with $R$ using a basis adapted to those two nested layers and $R$. Writing $r$ for dimension gives

$$
\begin{aligned}
 2m\|S\|^2
 &=6m+2r(P\cap Q)+2r(R\cap(P+Q))+2r(R\cap P\cap Q)\\
 &=12m+6r(C\cap(A+B)).
\end{aligned}
$$

The second line uses modularity, including $(R\cap P)+(R\cap Q)=R$ since the two summands contain $B,C$. The bracketing is fixed throughout.

Two different atoms switch exactly two of the three partial choices. Label the changed ones $A,B$ and their alternatives $A',B'$. Then $(A+B)\cap(A'+B')=0$ by the two internal splittings and complementarity across questions. Their intersections with the unchanged $C$ therefore have combined dimension at most $m$. The two squared energies sum to at most 15. They cannot both exceed $15/2$. The argument also works in a limit if the same identities hold up to vanishing normalized error. [Lean verifies the finite rank identity and incompatibility](lean/TetraStereo/Combinatorics/QuarterRank.lean) given the two energy hypotheses.

The [finite real flag obstruction](Balanced.md) avoids assuming a common subspace model for the residuals. It needs ordinary finite real or rational dimension in its approximations. Neither result excludes general rational rank structures.
