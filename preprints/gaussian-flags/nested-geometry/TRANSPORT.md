# A compulsory failure of convergence in any exact three-bit model

**Written theorem.** Work over the rationals with all signed linear paths of three fair bits, in a mass-one linear structure. Assume the nested Gaussian laws (O2) and disjoint independence (A2) in every binary frame, including its smaller supports. For laws on the original coordinates one also needs rank-preserving equivariance under binary changes of basis to transfer these tests. In particular the opposite signs on one coordinate use its singleton support. For an arbitrary binary basis, take the four canonical changes of splitting defined below. At least one of their sequences has tail diameter **at least 1/24** in normalized rank. Thus a construction using rank-convergent changes of splitting is impossible, even when all the individual Gaussian flags are continuous. This does not exclude flags with persistent changes at finer scales.

The argument uses no outside atom and no uniform bound on the number of grades. It applies also when the linear structure is a rank ultralimit. All maps below are ordinary linear maps with distinguished graphs, so their ranks, inverses where applicable and finite block constructions belong to the structure.

## Coordinates and conventions

Use a basis $p,q,r$ of the binary reading space, with dual $p^*,q^*,r^*$. A letter $p$ also denotes its positive singleton filtration. A dual letter $p^*$ denotes the negative singleton filtration determined by its kernel $qr$. Addition *inside a label* is binary. For example $(p+q)$ denotes a single positive reading. Write $H,-H$ for the full positive and negative flags and $\boxplus$ for addition of weights of simultaneously split flags.

Use the disjoint-sum theorem from [the operations proof](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/absolute-independence/REDUCTION.md). In a basis the six singleton and dual flags have coordinates $a,b,c,-a,-b,-c$, and the full flags have coordinates $a+b+c,-a-b-c$. This statement means finite rectangular cuts of the three coordinates are direct-sum cells of product mass. Steps of the indicated sums are rank limits of unions of cells. Here and below a union of cells means their direct sum.

To see this, the two opposite flags in each coordinate are perfectly anticorrelated by (O2) on their common support. At any real cut the two opposite steps are complementary by absence of atoms. The projections along the complements commute across the three supports by (A2). Indeed every plane construction splits over a complementary singleton cut since the two intersection ranks add to its entire rank. This also works for each of the negative singleton flags on the plane, since its kernel contains the outside point. Intersect with successive cuts to get the product masses. Finite rounding followed by disjoint addition gives the full flags. In particular a positive label is determined by any two distinct incident dual labels and $H$, by adding their three scores. The dual statement uses two distinct positive labels in the kernel and $-H$.

These reconstruction formulas are continuous for sequences of rank-preserving automorphisms acting on steps. At a fixed target threshold first use a finite rectangular approximation in the three input scores. Clip tails and choose a fine mesh, with error controlled by the tails and the Gaussian mass in a shrinking interval about the threshold. Each cell is a finite sum/intersection expression using upper and lower cuts. Equivalently an upper set of a grid is a sum of upper rectangles using just the indicated three flags. The error is unchanged by each automorphism. Convergence at the finitely many input cuts then gives convergence of the transformed sum. This argument also shows the full flags split over every coordinate cut. The set of spaces split by a fixed projection is closed in rank distance, by the intersection rank identity.

## Canonical changes of splitting

Choose increasing finite sets of real thresholds, containing zero, with dense union. They give bins including the two outer intervals. Endpoints have mass zero. For a positive move $p\to p+q$ fix the lower cuts of $p^*$ and change the upper cuts of $p$ to those of $(p+q)$. Indeed the dual to $(p+q)$ in the changed basis is still $p^*$. In each bin map the old summand isomorphically onto the new one by the identity on the common lower-flag subquotient. This determines an invertible map uniquely. Its difference from the identity strictly lowers the bin. Its graph is obtained from the two summands and the condition that the difference belong to the previous lower step. Sum these graphs over the bins.

This map preserves every subspace split by both bin decompositions. In each bin the two restricted summands identify with the same subquotient of the subspace. Consequently it preserves every positive flag on $qr$, every dual flag annihilating both $p$ and $(p+q)$, and both full flags. It preserves the complementary positive $r$ and dual $r^*$ at every threshold. In particular it commutes with both sides of the $r$ splitting. Only the chosen grid cuts of the lower flag are required here.

Define four sequences, at grid $n$,

* $X_n$ changes $p\to p+q$ by the positive construction.
* $Y_n$ changes $r^*\to r^*+q^*$ by the dual construction, fixing the lower $r^*$ cuts supplied by $r$.
* $Z_n$ changes $p\to p+r$ by the positive construction.
* $T_n$ changes $r^*\to r^*+p^*$ by the dual construction.

In the dual construction exchange the positive and dual roles. Every dual reading annihilating $r$ is preserved, since it is supported on the complementary plane before and after the change. For $Y_n$, the unchanged positive flags include $p,r$. For $T_n$ they include $q,r$. Every sequence preserves both full flags.

## The two orders of change

In this section statements about images of flags mean rank distance tending to zero at each fixed cut as $n$ increases. This is exact eventually at the defining grid cuts of the direct move. Density, monotonicity and continuity of Gaussian mass suffice at all other cuts. The reconstruction formulas give the other labels used here.

1. $Y_nX_n$ and $T_nX_nY_n$ both send $p$ to $(p+q+r)$. Indeed $Y_n$ takes $(p+q)$ to $(p+q+r)$ using its incident dual labels $r^*,p^*+q^*$. The first moves to $r^*+q^*$ and the second stays fixed. The same calculation for $T_n$ moves the first to $r^*+p^*$ and fixes the second.
2. $X_nY_n$ and $Z_nY_nX_n$ both send $r^*$ to $p^*+q^*+r^*$. Indeed $X_n$ takes $q^*+r^*$ to that label using the two positive points $p,(q+r)$ in its kernel. The second stays fixed and the first moves to $(p+q)$. The same calculation for $Z_n$ takes the first to $(p+r)$.
3. $Z_n$ and $T_n$ both take $p$ to $(p+r)$ and $r^*$ to $r^*+p^*$. For the indirect images reconstruct $p$ using $q^*,r^*$ and reconstruct $r^*$ using $p,q$.

In particular, writing $A_n=Y_nX_n$ and $B_n=X_nY_n$, the discrepancies
$$
 D_n=T_n^{-1}Z_n,\qquad
 P_n=A_n^{-1}T_nB_n,\qquad
 R_n=B_n^{-1}Z_nA_n
$$
asymptotically preserve every fixed upper cut of, respectively, both $p,r^*$, just $p$, and just $r^*$. Their corresponding lower cuts are preserved exactly on any fixed grid once $n$ is sufficiently large. For example $T_n$ preserves $p^*$ by dual support and $Z_n$ preserves $r$ by positive support. All products are read from right to left.

## A rank bound

Write $d(U,V)=\operatorname{rank}(U-V)$. For invertible maps this distance is bi-invariant. Let $e$ be the largest tail diameter among the four sequences, where the tail diameter is $\lim_{k\to\infty}\sup_{n,m\ge k}d(U_n,U_m)$.

We use a finite block observation. Suppose $F_m$ asymptotically preserves all summands of a fixed finite decomposition and $G-I$ strictly lowers a block order. Then
$$
 \operatorname{rank}(F_m-I)\le d(F_m,G)+o_m(1).
$$
Indeed replace $F_m$ by its block diagonal part with rank cost tending to zero. Each discarded block has rank bounded by the loss of its source summand under $F_m$. A block triangular map has rank at least the sum of its diagonal block ranks, by intersecting its image with the successive initial sums of the blocks and taking quotients. Apply this to the diagonal replacement minus $G$. The argument works equally for $G$ depending on $m$ with the fixed block order.

Fix a coarse grid $n$ and send $m$ to infinity first. The following three bounds use that observation.

* $D_m$ asymptotically preserves the joint $p,r^*$ bins. On this grid $D_n-I$ strictly lowers the joint order. Indeed $Z_n$ strictly lowers $p$ off its identity and preserves lower $r^*$ cuts. Conversely $T_n^{-1}$ strictly lowers $r^*$ off its identity and preserves lower $p$ cuts. Thus $\limsup_m d(D_m,I)\le 2e$ after sending $n$ to infinity.
* $P_m$ asymptotically preserves the $p$ bins. In its word replace $T_m$ by $Z_n$ and both occurrences of $X_m^{\pm1}$ by $X_n^{\pm1}$. Keep $Y_m$ unchanged. The resulting map is unitriangular in $p$, since $Y_m$ commutes with the $p$ bins and its diagonal contributions cancel. The first bound gives $\limsup_m d(P_m,I)\le 5e$, accounting for $2e$ to change $T_m$ to $Z_m$ and three coarse replacements of cost at most $e$ each in the iterated limit.
* Dually, replace $Z_m$ by $T_n$ in $R_m$ and the two $Y_m^{\pm1}$ by $Y_n^{\pm1}$. Here $X_m$ commutes with the $r^*$ bins. This gives $\limsup_m d(R_m,I)\le 5e$.

Thus $A_m$ is close to $T_mB_m$ and $B_m$ to $Z_mA_m$. By the triangle inequality and bi-invariance,
$$
 \limsup_m d(Z_m^2,I)
 \le \limsup_m\bigl(d(Z_m,T_m)+d(P_m,I)+d(R_m,I)\bigr)
 \le 12e.
$$
Every $Z_m$ is unitriangular, so $Z_m+I$ is invertible in characteristic zero. Hence $d(Z_m^2,I)=d(Z_m,I)$. One can use a moving median within each plane score to obtain a stronger estimate than at a fixed singleton cut.

Indeed put $L=p\boxplus r$ and $-L=(-H)\boxplus q$. These opposite flags are preserved by $Z_m$ since it preserves the full flags and $q$. The flag $W=(2p)\boxplus(-L)$ has score $a-c$ in the original basis. Its image approaches $(2(p+r))\boxplus(-L)$ by the same grid argument. Here $2(p+r)$ means twice the singleton flag of the binary label $(p+r)$. Since $L=p\boxplus(p+r)$ in the basis $p,q,(p+r)$, the latter flag is exactly opposite $W$. Their median steps each have rank $1/2$ and zero intersection. Consequently $\liminf_m d(Z_m,I)\ge1/2$, proving $e\ge1/24$.

The obstruction measures the changes of splitting inside refining bins. It places no lower bound on convergence of individual flag steps. A candidate may keep that convergence while the canonical maps fail to converge.
