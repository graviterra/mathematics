# Detecting an obstruction with finitely many integer rows

Consider a family of points $X_i$ over $\mathbb F_p$, indexed by a fixed finite set $I$ with $s=|I|\ge 2$. Suppose a sum of $p$ points can be zero only when all the indices are identical. Fix numbers $\theta_i>0$ with $\sum_i\theta_i=1$.

**There is an integer $L$ depending only on the weights and their index set** such that some row $r\in[-L,L]^I\cap\mathbb Z^I$ satisfies both conditions below.

- Modulo $p$, the row consists of the values of a single affine function at the points $X_i$.
- The average $\sum_i\theta_i r_i$ is not an integer.

This works in every ambient dimension. The [finite-box theorem](../lean/TetraStereo/Combinatorics/PhaseObstruction.lean) expresses the second condition as a nontrivial complex phase. The [affine-row theorem](../lean/TetraStereo/Combinatorics/PhaseSpan.lean) identifies the first with annihilation of every relation. The proof supplies existence of a bound. Computing a practical optimal bound is a separate question.

## Why a small frequency must exist

Let $H$ consist of the vectors $a$ over $\mathbb F_p$ such that $\sum_i a_i=0$ and $\sum_i a_i X_i=0$. Write $\chi_i(a)=\exp(2\pi\mathrm i\cdot a_i/p)$ using the standard nonnegative representative, and $z_i=\exp(2\pi\mathrm i\cdot\theta_i)$. No $\chi(a)$ can come arbitrarily close to $z$, uniformly in $p$ and $X$. Indeed, sufficiently close phases require all representatives to be positive and their sum divided by $p$ to be close to one. This quotient is an integer. The representatives would therefore be the multiplicities of a forbidden zero sum. [Uniform avoidance](../lean/TetraStereo/Combinatorics/PhaseLift.lean)

For unit complex coordinates $x_i$, write $D_m(x)=\sum_{0\le j<m}x^j$. Take $k=s+1$ and form

$$
P(x)=\left(\prod_i D_m(x_i)\right)^k
      \prod_i D_{km+1}(x_i^{-1}).
$$

Whenever some $|x_i-1|\ge\delta>0$, one factor $D_m$ has magnitude at most $2/\delta$. Every other factor has magnitude at most its number of terms. Thus $|P(x)|<m^{sk}$ for all sufficiently large $m$. Apply this to every $x_i=\chi_i(a)/z_i$. [Peak estimate](../lean/TetraStereo/Combinatorics/PhasePeak.lean)

Now expand $P$. Its frequencies are differences between a sum of $k$ vectors with entries in $[0,m-1]$ and one vector with entries in $[0,km]$. For each choice of the first $k$ vectors the last can equal their sum. That gives $m^{sk}$ constant terms. On averaging over $H$, nontrivial characters vanish. If every frequency trivial on $H$ also had phase one at $z$, every other surviving term would contribute one. The average would then have real part at least $m^{sk}$, a contradiction. A separating frequency therefore exists with $L=km$. [Finite character average](../lean/TetraStereo/Combinatorics/PhaseMean.lean)

## From finite to recurring families

For each support and integer row, record whether it belongs to the affine row space along an ultrafilter refining the tails of a sequence with $p_j\ge j$. Any finite list of these decisions is realized together at arbitrarily large primes. These row sets are closed under integral linear combinations, restriction and division by nonzero integers whenever the quotient is integral. The finite box makes it possible to select one separating row that persists along the ultrafilter.

For the multiplicities of any comparison, the resulting row contradicts integrality. This proves the exact obstruction needed in the gluing theorem without a hypothesis about convergence of measures. See [comparison weights](../lean/TetraStereo/Combinatorics/PhaseCompare.lean), [the obstruction](../lean/TetraStereo/Combinatorics/PhaseObstruction.lean) and [the limiting row system](../lean/TetraStereo/Combinatorics/PhaseLimit.lean).

In particular, a failure of stabilization in dimension $d$ would give a recurring family on $L(d)+1$ labels for which no simultaneous $d$-dimensional lift covers all comparison supports. Producing such a lift or excluding the other geometric possibilities in dimension five remains the job of the classification proof.
