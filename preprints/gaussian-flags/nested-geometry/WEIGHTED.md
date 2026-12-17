# A uniform gap for weighted exterior models

Use bit units, so that each singleton has variance one and each plane has variance two. In entropy units multiply all covariances below by $\log 2$.

**Theorem.** Consider seven singleton flags on the full exterior algebra of a finite-dimensional rational space, obtained from arbitrary nonnegative degree-one flags by the signed-monomial construction below. Assume exact independence of each outside singleton from unary lattice constructions on the three points of the opposite line, at all thresholds. For any seven centered plane flags of variance two, even flags outside the exterior construction, the mean of the 21 incident covariances satisfies
$$
  \frac1{21}\sum_L\sum_{p\in L}\langle X_p,Y_L\rangle
  \le 1-\frac1{512}.
$$
The bound persists for arbitrarily many weighted tensor slots, direct mixtures with the indicated normalizations, and rank limits as specified below. There is also a signed version if each line and outside point have a degree-one support splitting. No Gaussian assumption is needed in the finite estimate. The obstruction concerns this representation of the singleton flags. General normalized dimension lattices and arbitrary flags on the exterior space as singletons remain outside its scope.

## 1. The metric and the representation

A decreasing flag $F$ on $V$ gives a real weight $x_i$ to each vector of an adapted basis. Use counting measure on the degree-one basis, so $\|F\|^2=\sum_i x_i^2$. The lift $E(F)$ on $\Lambda V$ assigns the monomial indexed by $I$ the score
$$
   \sum_i (2\mathbf 1_{i\in I}-1)x_i .
$$
This is independent of the adapted basis since upper triangular substitutions only raise weights. Use normalized rank on the exterior space. Two flags have a common adapted basis. Its independent fair inclusion signs give
$$
 \langle E(F),E(H)\rangle=\sum_i x_i y_i,\qquad
 d(E(F),E(H))^2=\sum_i(x_i-y_i)^2,\qquad
 E(F)\boxplus E(H)=E(F\boxplus H).
$$
Here $\boxplus$ adds the two scores in a common splitting. The step it defines is an upper set of the two-chain grid, hence intrinsic. Each lifted flag has mean zero. Tensor slots with additive scores combine into one exterior lift on the direct sum of their degree-one spaces.

Write $X_p=E(F_p)$. For now suppose the positive supports $A_p=F_p^{>0}$ satisfy
$$
 A_p\cap\sum_{i\in L} A_i=0\qquad(p\notin L). \tag{1}
$$
This follows from the stated independence for nonnegative grades. Indeed $T_L=(X_i\boxplus X_j)\boxplus X_k$ for $L=\{i,j,k\}$ is constructible at each cut by finite sums and intersections. By the preceding identity it is an exterior lift. Its degree-one positive support is $A_i+A_j+A_k$, since the positive support of the sum of two nonnegative flags is the sum of their supports. Independence gives $\langle X_p,T_L\rangle=0$. The common degree-one splitting expresses this as a sum of nonnegative products, so none can be positive. This is (1). In particular any two distinct point supports are disjoint, by taking a line through one and avoiding the other. Their covariance is zero.

## 2. A rank inequality with unequal dimensions

Take seven subspaces $U_p$ satisfying (1) with $U$ in place of $A$, over any field of characteristic different from two. Write $r_p=\dim U_p$. For every incidence define the directed error
$$
 e_{p,L}=\dim U_p-\dim\bigl(U_p\cap(U_i+U_j)\bigr),\qquad L=\{p,i,j\}.
$$
Then
$$
  \sum_{p\in L,\,L} e_{p,L}\ \ge\ \tfrac34\sum_p r_p. \tag{2}
$$

For an ordered binary basis $x,y,z$, write $d=x+y$, $e=x+z$, $f=y+z$, $g=x+y+z$. Use capitals for the corresponding subspaces and concatenated labels for lines. In $G$ require
$$
 v=d'+z'=e'+y'=f'+x'\in(D+Z)\cap(E+Y)\cap(F+X).
$$
The three conditions together cost codimension at most $e_{g,gdz}+e_{g,gey}+e_{g,gfx}$. Each decomposition is unique by pairwise disjointness, so the map to $d'$ is linear. Requiring $d'\in X+Y$ costs at most $e_{d,dxy}$ more. Then $v\in X+Y+Z$. Consequently $e'\in E\cap(X+Y+Z)\subset X+Z$, since $Y$ misses the whole line span $X+Z+E$. Likewise $f'\in Y+Z$. The sum $X+Y+Z$ is direct by (1), so its three coordinates of $v$ are exactly $x',y',z'$. Hence $2v=d'+e'+f'$. The outsider $G$ misses $D+E+F$, so $v=0$. This proves
$$
 r_g\le e_{g,gdz}+e_{g,gey}+e_{g,gfx}+e_{d,dxy}.
$$
Average over all 168 ordered binary bases. Each of the four directed incidences is separately uniform on the 21 incidences by transitivity, and $g$ is uniform on the seven points. Thus $(\sum r_p)/7\le 4(\sum e_{p,L})/21$, proving (2). No rank equality was used.

## 3. Integrating the errors

Set $S_{ij}=F_i\boxplus F_j$ and $N=\sum_p\|F_p\|^2$. At each positive threshold $t$, put $U_i=F_i^t$. Under (1), $S_{ij}^t=U_i+U_j$ since the positive supports are disjoint. For the rank distance $\rho(B,C)=\dim B+\dim C-2\dim(B\cap C)$ the direction from $S_{ij}^t$ to $S_{ik}^t$ costs
$$
 \dim S_{ij}^t-\dim(S_{ij}^t\cap S_{ik}^t)=e_{j,L}.
$$
The reverse costs $e_{k,L}$. Among the three unordered comparisons on each line every error occurs twice. Sum over these 21 comparisons, denoted by $\sum_*$, and integrate against $2t\,dt$. For each comparison let $a,b$ be the two weights in a common adapted basis for that comparison alone. By (2),
$$
 \sum_*\sum_{\rm basis}|a^2-b^2|
 =\int_0^\infty 2t\sum_*\rho(S_{ij}^t,S_{ik}^t)\,dt
 \ge \tfrac32 N.
$$
Each $S_{ij}$ occurs in two comparisons and has squared norm $\|F_i\|^2+\|F_j\|^2$. Each point occurs in six pairs. Thus $\sum_*\sum_{\rm basis}(a+b)^2\le24N$. Cauchy–Schwarz proves
$$
 D:=\sum_* d(S_{ij},S_{ik})^2\ \ge\ \frac{3}{32}N. \tag{3}
$$

**Signed version.** Suppose for each line and outsider there is a splitting of $V$ into two summands with the three line flags supported on the first and the outsider flag on the second, extending each by zero weights on the other summand. Apply (2) separately to positive cuts and to positive cuts of the reversed dual flags (negate weights in the dual basis). Both satisfy (1), and either kind of cut of a pair sum is the sum of the corresponding cuts. This replaces $|a^2-b^2|$ by $\bigl|a|a|-b|b|\bigr|$, meaning the absolute difference of $s\mapsto s|s|$ at $a,b$. It is bounded by $|a-b|(|a|+|b|)$. The denominator estimate with $|a|+|b|$ and (3) are unchanged.

## 4. The plane flags cannot repair the loss

For any plane flag $Y_L$, the flag midpoint inequality gives
$$
 d(E(S_{ij}),Y_L)^2\le
 \|X_i\|^2+\|X_j\|^2+\|Y_L\|^2
 -2\langle X_i,Y_L\rangle-2\langle X_j,Y_L\rangle.
$$
Indeed the sum flag pairs with a third flag at least as highly as the sum of the two pairings, and the two singleton flags are orthogonal. This is the finite interpolation inequality in [the operations proof](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/absolute-independence/REDUCTION.md), Section 1. Sum over the 21 pairs. For $\Delta=1-\frac1{21}\sum_L\sum_{p\in L}\langle X_p,Y_L\rangle$, the result is at most $84\Delta$. On each line the three squared distances among the lifted sums total at most four times the sum of their squared distances to $Y_L$, by the triangle inequality. Isometry, (3), and $N=7$ now give
$$
 336\Delta\ \ge\ D\ \ge\ 21/32,
$$
as claimed. The finite estimate requires only $N=7$ and $\sum_L\|Y_L\|^2=14$. Integrating before normalizing therefore allows direct mixtures, including variable fibre dimensions, when the planes are measurable flags in those fibres.

## 5. Exact independence only in the limit

For nonnegative singleton weights one can even dispense with (1) at finite stages. Write $c_{ij}=\langle X_i,X_j\rangle$ and $b_{p,L}=\langle X_p,T_L\rangle$ for the outsider test above. All are nonnegative. Suppose $N\to7$ and all these covariances tend to zero. At each $t>0$ trim $U_p=F_p^t$ by taking a complement in $U_p$ of the sum of its four intersections with outsider line spans $\sum_{i\in L}U_i$. The remaining spaces satisfy (1). Their total dimension loss $h(t)$ obeys
$$
 \int_0^\infty 2t h(t)\,dt\le\sum_{p\notin L} b_{p,L}.
$$
Indeed each span lies in the corresponding cut of the degree-one iterated sum and the integrated intersection counts $\min(a,b)^2\le ab$. Only finitely many cuts occur at each stage.

Moreover $S_{ij}^t$ contains $U_i+U_j$. The integrated excess in dimension is at most $3c_{ij}$ since $(a+b)^2-\max(a,b)^2\le3ab$. Replacing the original pair-sum cuts by sums of trimmed cuts thus costs in total at most $6h(t)$ plus the pair excesses at each threshold. Every pair enters two comparisons. The rank triangle inequality and (2) applied to the trimmed spaces give
$$
 \sum_*\sum_{\rm basis}|a^2-b^2|
 \ge\tfrac32 N-\tfrac{27}{2}\sum_{p\notin L} b_{p,L}-6\sum_{i<j}c_{ij}.
$$
The Cauchy denominator is now at most $24N+8\sum_{i<j}c_{ij}$. Thus (3) holds up to a vanishing error. The plane estimate likewise has just $2c_{ij}$ extra on each right side.

For a rank limit with the Gaussian singleton laws and limiting second moments, the covariance hypotheses here follow from exact unary independence in the limit. To see this without assuming any regularity of the iterated sum law, round and clip each input on a finite grid of continuity thresholds. The two successive sums of rounded flags are finite lattice expressions at each cut. Their pairings with a rounded outsider converge to the corresponding rank-limit pairings, which vanish after centering by independence. The approximation error tends uniformly to zero in the limiting mean square by the marginal second moment convergence. The sum operation is Lipschitz in the sense $d(F\boxplus H,F'\boxplus H')\le d(F,F')+d(H,H')$ by convexity of distance along flag segments, so the same approximations work for the iterated sums. Cauchy–Schwarz for each two-flag law, or polarization and the triangle inequality, then passes covariances to the limit. This also identifies the limiting pair-sum distances and allows arbitrary plane flags in the limit by the midpoint argument in Section 4. For a single exterior lift per stage, bounded singleton second moments already give uniform integrability of squares by the fair-sign fourth moment bound $\mathbb E X^4\le3(\mathbb E X^2)^2$.

The omitted case is a singleton score with structure beyond the additive exterior lift, or general signed degree-one grades without the stated support splittings. The proof gives no contradiction to the full filtration axioms in those cases.

## 6. A stronger bound by removing a common direction

For nonnegative lifts satisfying (1) at each finite stage, the mean covariance is at most **255/256**. This includes the case of exact unary independence at each stage. The improvement uses the fact that each comparison has a point in common. It does not require the three sums to split simultaneously.

In the comparison of $S_{ij}$ with $S_{ik}$ pass to $V/A_i$, where $A_i$ is the **entire** positive support of $F_i$. Both flags restrict to the same flag on $A_i$. In the quotient their positive cuts are the images of $U_j$ and $U_k$, with $U_j=F_j^t$ as before. The quotient norms squared are exactly the original norms squared of $F_j$ and $F_k$ by (1). The squared comparison distance does not increase under this passage. Indeed at any two thresholds the intersection of the original cuts maps into the intersection of their images, with kernel the intersection of their restrictions. Integrate over the two positive thresholds. The original pairing is at most the sum of the restricted and quotient pairings, while each squared norm splits exactly. The restricted distance is zero.

The directed rank lost at level $t$ by the image of $U_j$ against the image of $U_k$ is
$$
  \dim U_j-\dim(U_j\cap(A_i+U_k)).
$$
Call its sum over the 42 ordered triples $(j,i,k)$ on lines $B(t)$. To see why this sum still suffices, repeat Section 2 with $g$ in $U_g$, taking
$$
  v=d'+z'=e'+y'=f'+x',
  \quad d'\in U_d, e'\in U_e, f'\in U_f,
  \quad z'\in A_z, y'\in A_y, x'\in A_x .
$$
For the fourth condition require $d'\in U_x+A_y$. Now apply the four-error argument to the full supports. Each condition costs at most the corresponding directed quotient loss. Each of the four directed triples is uniform on the 42 ordered line triples. Thus $B(t)\ge (3/2)\sum_p\dim U_p$. In particular the integrated left side is still at least $3N/2$.

Every point occurs in six quotient flags counted with multiplicity, as each of its three lines gives two choices of common point. The Cauchy denominator is at most $12N$ instead of $24N$. Consequently $D\ge 3N/16$, and Section 4 gives $\Delta\ge 1/256$. The estimate passes to limits of these models with convergence of the indicated second moments. We retain the weaker bound in Section 5 when independence is imposed only in the limit.
