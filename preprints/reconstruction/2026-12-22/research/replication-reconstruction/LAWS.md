# Recovering a law on subspaces from projector moments

**Graviterra** · Independent composition

[Overview](README.md) · [Subspace theorem](SUBSPACES.md)

Here is one probability model where exactly the same tensor contains both answers. This is a written proof about exact population observations.

Fix a real Euclidean space $V$ of dimension $d>0$. Identify each subspace $A$ with its orthogonal projector $P_A$. Draw one latent subspace from a Borel probability law $\mu$ on these projectors. Conditional on that choice, repeat a measurement independently $n$ times. Observe the operator
$$
 M_n(\mu)=\int P_A^{\otimes n}\,d\mu(A)
 \quad\text{on }V^{\otimes n}.
$$
Choose unit vectors $v_1,\ldots,v_n$ freely and separately for the slots. Ask for a binary response of success probability $\|P_Av_j\|^2$ in slot $j$. All joint success probabilities at these settings determine $M_n$. Indeed the probes give $v_j^\mathsf T P_Av_j$, and polarization in each slot recovers all products of entries. Copy counts refer to group sizes, with no assertion about how many groups estimate the probabilities accurately.

For a finite law $\mu=\sum_i w_i\delta_{A_i}$ with positive weights,
$$
 \operatorname{im}M_n(\mu)=\sum_i A_i^{\otimes n}.
$$
Each tensor power is an orthogonal projection. The kernel of their positive weighted sum is the intersection of their kernels by the quadratic form identity. Take orthogonal complements. Thus taking the range forgets every weight and every subspace contained in another.

## One order suffices, even against unrestricted competitors

**Theorem.** If $\mu$ is supported on at most $m\ge1$ subspaces, $M_m(\mu)$ determines $\mu$ among all Borel probability laws on subspaces. Nested members and the zero subspace are allowed. The bound is sharp in dimension at least two.

First, the linear operation multiplying two adjacent endomorphism factors sends $M_n$ to $M_{n-1}$ for $n\ge2$, since $P^2=P$. The degree-zero moment is the known mass one. So $M_m$ gives expectations of all polynomials of degree at most $m$ in the matrix entries.

For a fixed orthogonal projection $Q$, on the set of projections the squared distance is **affine** in $P$,
$$
 D_Q(P)=\|P-Q\|_{\mathrm F}^2
       =\operatorname{tr}P+\operatorname{tr}Q-2\operatorname{tr}(PQ).
$$
It is nonnegative and vanishes precisely when $P=Q$. For any list of $s\le m$ projections,
$$
 \int \prod_{i=1}^s D_{Q_i}(P)\,d\mu(P)=0
 \quad\Longleftrightarrow\quad
 \mu(\{Q_1,\ldots,Q_s\})=1.
$$
Thus lists of minimum size giving zero identify the support, up to permutation. Every law with the same moment is supported on that list. For distinct support points the weights are then
$$
 w_i=
 \frac{\displaystyle\int\prod_{j\ne i} D_{Q_j}(P)\,d\mu(P)}
      {\displaystyle\prod_{j\ne i} D_{Q_j}(Q_i)}.
$$
Empty products are one. The result makes no numerical stability claim when support points approach one another.

For sharpness, within a fixed plane take the $m$ equally probable lines at angles $\theta_j=\theta_0+j\pi/m$, $0\le j<m$. Their projector entries are linear combinations of $1,\cos(2\theta),\sin(2\theta)$. A product of $n<m$ entries has Fourier modes $e^{2ik\theta}$ with $|k|\le n$. Averaging over $j$ kills every nonconstant mode by the geometric sum. Thus distinct rotations of the list agree in every lower degree. The mode $e^{2im\theta}$ is a degree-$m$ polynomial in the entries, and its average is $e^{2im\theta_0}$.

## What stays fixed

If the latent subspace is resampled independently in every slot, the observation becomes $M_1^{\otimes n}$. No higher moment can then be learned from those products. In the binary experiment one can instead keep the latent choice fixed and vary the probes. A basis adapted to $Q$ gives a useful test. Independently in each slot, choose a basis vector uniformly, predict its response from $Q$, and record whether the actual response disagrees. Conditional on $P$, the mismatch probability is $D_Q(P)/d$. The proof's product is therefore a probability of simultaneous mismatches, up to $d^s$.

This proof works because the latent parameters have nonnegative affine functions vanishing at individual points. For comparison, [Vandermeulen and Scott](https://arxiv.org/abs/1502.06644) give the sharp $2m-1$ group size for general mixtures with at most $m$ components. [Vandermeulen and Saitenmacher](https://arxiv.org/abs/2207.11164) give refinements under linear independence assumptions. The projector argument specifies its observation and proves uniqueness even against competitors without a support bound. No priority claim is made.

## Two consequences

* Every law on this compact space is determined by the whole sequence. Polynomials in entries contain the constants and separate points, hence are uniformly dense in continuous functions by Stone–Weierstrass. A finite list of orders determines the law among all competitors **if and only if its support is finite**. Indeed, by Carathéodory's theorem the convex hull of the compact set of operators $P^{\otimes n}$ is compact in finite dimensions. Each mean belongs to it and so has a finite atomic realization, also matching all lower moments. This rules out finite determination for every law of infinite support.
* A finite flag with a known, fixed grid of cuts can be encoded by the block diagonal projection onto the direct sum of its labelled cuts. Applying the theorem to this projection recovers the joint law of at most $m$ such flags at order $m$. Here the cut labels remain visible in every slot.
