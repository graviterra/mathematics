# Two tests for the next construction

These are written deductions for the [signed finite-stage question](https://github.com/graviterra/mathematics/blob/af8beb815ae5986d55eb694288ff337e45ade589/preprints/gaussian-flags/nested-geometry/CRITERION.md). They are independent of the finite matrix certificate in the [four-direction note](FOUR.md).

## 1. Unbounded score resolution alone is insufficient

Even nested nonnegative exterior weights followed by nonlinear monotone scoring have a uniform obstruction under the separation hypothesis below. This extends the reasoning of the [weighted exterior note](https://github.com/graviterra/mathematics/blob/af8beb815ae5986d55eb694288ff337e45ade589/preprints/gaussian-flags/nested-geometry/WEIGHTED.md#6-a-stronger-bound-by-removing-a-common-direction) by applying the ring-noise Walsh expansion to the scores.

Let each positive reading be a nonnegative degree-one flag on a finite-dimensional rational space. On the full exterior algebra use a nondecreasing function of the signed sum of its degree-one grades on the inclusion mask. Normalize each resulting score $f_p$ to mean zero and variance one. Let $A_p$ be the degree-one support after removing uninfluential bits. Assume

$$
A_p\cap\sum_{i\in L} A_i=0 \qquad(p\notin L).
$$

This hypothesis holds in particular when the negative readings are also such monotone exterior scores on the dual space under the complementary monomial identification, with exact signed opposition and independence. Indeed choose a basis adapted to a positive flag and the reversed dual flag. The two scores are increasing and decreasing functions of the same independent bits, respectively. Opposition forces identical sets of influential bits. Independence forces disjoint influential sets. To see the latter, reverse the sign of the decreasing score and condition on a shared influential bit. The covariance of the conditional means is strictly positive, and the conditional covariances are nonnegative by induction on the remaining bits. An inactive bit can only occur after the active prefix in decreasing order, since swapping a lower grade for a higher one can only increase the score. Equal grades have the same activity. Thus the active dual subspace for $L$ annihilates the three active supports on $L$ and pairs perfectly with each outsider. With arbitrary negative inputs retain the explicit support hypothesis.

**Turn nonlinear scores into degree-one weights.** Let

$$
w_i(f)=\sum_{S\ni i}\widehat f(S)^2/|S|.
$$

Their sum is the variance. These weights inherit the original order. For bits $i,j$ of higher and lower grades define functions of the remaining bits by $\alpha=(f_{++}-f_{--})/4$ and $\beta=(f_{+-}-f_{-+})/4$. Both are nonnegative. The Fourier coefficients carrying just $i$ or just $j$ of the two are those of $\alpha+\beta$ and $\alpha-\beta$. Therefore

$$
w_i-w_j=4\int_0^1\mathbb E[\alpha(X)\beta(Y_t)]\,dt\ge0,
$$

where each sign of the uniform mask $X$ is retained in $Y_t$ with probability $t$ and independently resampled otherwise. Each Walsh character on $r$ bits acquires factor $t^r$, which integrates to $1/(r+1)$. Ties give equal weights. Give the new linear flags grades $\sqrt{w_i}$.

**Compare through a common point.** For a line $\{p,q,r\}$ pass to the exterior grading by $A_q$ as in [the four-direction proof](FOUR.md). This works for a nested flag because a basis adapted to $A_q$ and the whole $p$ flag can be chosen by lifting a basis adapted to the projected flag, and likewise for $r$. The $q$ contribution cancels. In the quotient choose one basis simultaneously adapted to the projected flags for $p,r$. They share some bits. Other bits occur only in one score. The paired nonlinear covariance is the sum of Fourier products on the shared nonempty subsets. Allocate each product equally to its bits. Cauchy–Schwarz bounds the contribution at a matched pair of coordinates $i,j$ by $\sqrt{w_i(f_p)w_j(f_r)}$. The nonlinear mean squared distance is consequently at least the linear squared distance of the projected square-root flags. Passing to the grading did not increase the distance.

**Sum the comparisons.** Write $N=7$ for the total energy of the new linear flags and $D_0$ for the sum of the 21 projected squared comparisons. At threshold $t>0$ write $U_i$ for the new linear cut. Sum the 42 directed losses

$$
\dim U_j-\dim(U_j\cap(A_i+U_k))
$$

over ordered triples on the seven lines. Their sum is at least $(3/2)\sum_p\dim U_p$. Indeed in the four-error argument take the vector in $U_g$, require the three pair components in $U_d,U_e,U_f$ while allowing $A_z,A_y,A_x$ for the other components, then require the $U_d$ component to be in $U_x+A_y$. Averaging over 168 ordered binary bases counts each of the four directed triples uniformly. The original support separation ensures uniqueness of the decompositions, elimination of the other coordinates and the final zero intersection.

Integrate against $2t\,dt$. Writing $a,b$ for the paired projected grades across all comparisons gives $\sum|a^2-b^2|\ge3N/2$. Each point appears six times, and projection loses no marginal grades. Hence $\sum(a+b)^2=12N-D_0$. Cauchy gives

$$
D_0(12N-D_0)\ge 9N^2/4,\qquad
D\ge D_0/21\ge (4-\sqrt{15})/2.
$$

The last step uses exact independence to add a common spectator without changing the pair comparison. The bound is about 0.06351. It is weaker than the sharp $1/2$ for the more restrictive count-based family but excludes many more exterior regradings as a path to zero.

## 2. A necessary condition beyond exterior models

Fix a binary line. Let $E$ be the algebra of endomorphisms preserving its **three positive** flags at all levels. Consider any filtration by $E$-stable subspaces with semisimple successive quotients, meaning direct sums of simple $E$-modules. If the signed stages have standard Gaussian marginal limits and $D\to0$, the normalized dimension of each fixed layer counted from the bottom must tend to zero. In particular the minimum possible length of such a filtration must diverge on every line.

Pick two distinct outside points $j,k$. Their sum $p$ lies on the line. Use $R_j,R_k$ for their positive readings. Each has the same opposite, the negative reading for the line. By the finite independence criterion their bin projections belong to $E$. Every $E$-stable subspace has proportional intersection dimensions with those bins, so every successive quotient inherits the full marginal distributions.

The error between $P_p+R_j$ and $P_p+R_k$ is at most $D$ by adding the common spectator of their plane. Pass to the associated graded for the chosen filtration. The total error cannot increase. The pair-sum cut for $R_j$ is a direct sum over its bins of the projections of the corresponding shifted $P_p$ cuts. This formula descends to each layer because the projections preserve every $P_p$ cut and all filtration steps. It also holds for $R_k$. Split each semisimple quotient into simple submodules adapted to the induced chain of $P_p$ cuts by successive complements. The projections of both outsiders preserve each simple summand. The $P_p$ score is constant there and cancels. Thus the normalized layer-weighted sum of the squared errors between the two induced outside flags is at most $D$.

Let $\alpha_i$ be the relative dimension of a layer and $\beta_{i-1}$ the sum of the earlier relative dimensions. Fix a real threshold $t$ and a gap $g>0$. Put $u=\Pr(R_j\ge t+g)$ and $v=\Pr(R_k\ge t)$. On this layer the relative intersection mass, measured against the entire space, is at least $\alpha_i u-D/g^2$, since each missed dimension costs at least $g^2$. On the other hand projecting two subspaces modulo the earlier steps can increase the dimension of their intersection by at most $\beta_{i-1}$ in relative units. This follows from the dimension formula for a sum and intersection. Independence of $R_j,R_k$ gives global intersection mass $uv$. Consequently

$$
\alpha_i u\le uv+\beta_{i-1}+D/g^2.
$$

With fixed $t,g$ the first tail mass tends to a strictly positive number. Starting with $\beta_0=0$ and inducting over fixed layers gives $\limsup\alpha_i\le\Pr(Z\ge t)$ for a standard normal $Z$. Let $t$ increase without bound. This proves the claim. A construction with long filtrations need not succeed. The result singles out extension structure that a successful construction must use.
