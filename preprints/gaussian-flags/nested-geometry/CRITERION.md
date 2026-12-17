# One scalar test for all signed chains on three bits

This criterion constructs the nested laws in a rank limit if one measurement can be driven to its endpoint. Use bit units. The binary reading space $H$ has dimension three. A point is a nonzero reading, and a negative singleton is indexed by a nonzero dual reading $u$. Its surviving plane at time zero is $\ker u$. A frame $B=(p_1,p_2,p_3)$ has dual frame $(u_1,u_2,u_3)$.

## What the input must already do

At each stage of a sequence of rational finite spaces give seven positive flags $P_p$ and seven negative flags $N_u$.

* In each frame these split with scores $a_1,a_2,a_3$ and $-a_1,-a_2,-a_3$ respectively. The $a_i$ are independent, centered and of variance one. Their marginal distributions converge to standard normal laws. Their squares are uniformly integrable by convergence of the second moments.
* For every division of every frame into complementary blocks impose exact (A2) for all matrix constructions from the singleton steps in those blocks. A block uses **all** positive points in its span and negative labels annihilating the other block. Thus each entire binary line is tested against every complementary singleton. A tensor factorization for each division suffices.

The [signed example](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/absolute-independence/SIGNED.md) meets these conditions after replication. They alone leave the covariance question open.

Write $T_B^+$ for the three-score sum in a frame and $T_B^-$ for the sum of its three negative flags. Let $D$ be the maximum of $d(T_B^\sigma,T_{B'}^\sigma)^2$ over both signs and all pairs of frames, where $d^2$ is the mean squared difference in the two-flag splitting. There are only 28 unordered frames.

**Criterion.** Along the chosen rank ultralimit the following are equivalent.

1. The limiting singleton data extend to all real weighted chains of binary linear partitions with (O2) and exact (A2) in every frame and on its smaller supports.
2. $D$ tends to zero.
3. There are two anchor flags $H_+,H_-$ of squared norm three at each stage such that
$$
 C=\frac1{14}\left(\sum_p\langle H_+,P_p\rangle
              +\sum_u\langle H_-,N_u\rangle\right)
 \longrightarrow 1.
$$

The anchors may be the two totals of a *single fixed frame*. For any anchors $C\le1$ and $D\le672(1-C)$. When symmetry makes all fourteen pairings equal, measuring just one suffices.

## Proof

A two-flag sum pairs with a test flag at least as highly as the sum of the two pairings. This follows from the grid inequality in [the operations proof](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/absolute-independence/REDUCTION.md). Applying it twice gives, for example,
$$
 d(H_+,T_B^+)^2\le 6-2\sum_{p\in B}\langle H_+,P_p\rangle.
$$
Individual pairings need not be bounded by one in this argument. Sum over the 28 frames for each sign. Each point occurs in 12 frames. Adding both signs gives an upper bound $336(1-C)$ on the sum of all squared distances to the respective anchors. This proves $C\le1$. For a worst pair of distinct frames the triangle inequality squared costs at most twice this sum. Conversely take the anchors to be the two totals of one fixed frame. In any frame its total pairs to one with each constituent by independence. Replacing this total by its anchor changes the pairing by at most $(\sqrt3+1)\sqrt D$ by polarization and the triangle inequality, since both totals have the same norm. This proves the equivalence of 2 and 3.

To pass from totals to planes, choose two bases of the same plane and the same outside point. The squared distance between the positive pair sums **equals** that between the corresponding totals. The outside score is added on both sides. Its cuts split both plane flags jointly with product ranks by (A2), including their rectangle intersections. This is the product-grid identity of Section 3 of the operations proof, with identical second input. Apply the same argument in the dual. Thus every sum for a given subspace, of either polarity, is well defined up to distance $\sqrt D$.

For a weighted chain choose any adapted basis and assign the score $\sum_i t_i a_i$ with the original loss times $t_i$. Use the positive singleton for $t_i>0$ and its opposite for $t_i<0$. Above zero resolve the score into a nonnegative combination of sums on successive surviving subspaces. Below zero use analogous sums on their annihilators with positive lengths. For times $a\ge b\ge c\ge0$ the coefficients are $a-b,b-c,c$ on the point, plane and total. Negative times use reversed dual order since the dual directions lost by a cut span the annihilator of its surviving directions.

Every term has a limiting flag independent of basis. More quantitatively, changing the adapted basis changes the whole flag by distance at most
$$
 \big(\max(0,\max_i t_i)-\min(0,\min_i t_i)\big)\sqrt D .
$$
Indeed the sum of interval lengths is the prefactor. The flag midpoint inequality implies that moving one endpoint moves the midpoint by at most half as much. To see this, apply the inequality to two segments with the other endpoint shared, first testing against the second midpoint, then bounding its squared distance to the first moving endpoint by the same inequality. The two squared lengths cancel. Thus addition costs at most the sum of the errors. In each individual frame all additions take place in one splitting. No associativity for arbitrary flags is invoked.

For two chains on a common support admitting a common refinement, choose a basis adapted to that refinement within the support and extend by zeros outside. Their limiting scores are linear combinations of the same independent Gaussian triple. The covariance is the dot product of their ordered time lists on the support, exactly the entropy pairing in bit units. Distance tending to zero identifies the limiting cuts at every threshold by bounding the mass crossing it with a shrinking interval and the mean squared error. The identically zero path is handled exactly. Thus we have (O2). Each supported path can be computed in a frame respecting the given division into blocks. Its finite steps are built within the block by sums and intersections. The [rank construction](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/absolute-independence/ULTRALIMIT.md) transfers exact (A2) for arbitrary matrix constructions. This proves sufficiency.

Conversely (O2) with (A2) forces disjoint addition by the operations proof. All positive frame sums give the same full positive path and all negative sums the same full negative path. Finite sums pass to the limit in the flag metric by clipping and rounding the inputs, using the marginal second moments and continuity of addition. Thus $D$ tends to zero. This proves necessity.

The criterion controls nested covariance. Gaussianity for pairs away from a common chain, equivariance, replication across arbitrary supports and the arithmetic axioms are separate requirements.
