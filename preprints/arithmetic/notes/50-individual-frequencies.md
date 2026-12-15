# The loudness bit contains every primary component

## 1. Uniform measurement

Use the notation of [note 49](49-loudness.md). On units of an odd modulus put $B(a)=+1$ when $|T_N(a)|>1$ and $B(a)=-1$ otherwise. Set $B=0$ on nonunits, which can be recognized by a gcd. For this note the frequency convention is
$$
                  \widehat B(k)=N^{-1}\sum_{a\bmod N} B(a)e(-ka/N).
$$

**Theorem.** If every prime factor exceeds $4096b^2$, then for every $i$,
$$
             \widehat B(2E_i)\ge\frac1{50\sqrt s}.             \tag{1}
$$
The value is real because $B$ is even. When there are at least two prime factors, $\gcd(2E_i,N)=N/m_i$ is a proper divisor. Thus the binary threshold places a total squared Fourier mass of at least $1/2500$ on the $s$ designated frequencies, regardless of the number of primary components. All assumptions on small primes can be enforced by trial division with polynomial cost.

The proof differs from the deterministic decoding proof in note 49. That argument needs only one frequency among any of the nonconstant harmonics of the logarithm. Here the conclusion identifies each fundamental frequency of the component scores in the **ordinary Fourier transform of the bit itself**.

## 2. A lower bound for a continuous model

Take independent uniform $\theta_i$ on the unit circle parametrized by $[0,1)$ and write
$$
       Z_i=\cos(2\pi\theta_i),\quad
       X_i=\log|1+e(\theta_i)|=\tfrac12\log(2+2Z_i),
       \quad S=\sum_i X_i,\quad G=\operatorname{sgn} S .
$$
At the isolated singularity one may use the limiting sign in defining $G$. The continuous mean of each $X_i$ is zero, its second moment is $\pi^2/12>4/5$ and its fourth moment is at most 9, as in section 3 of note 49. Independence gives $\mathbb E S^4\le9s^2$. By exchangeability and Hölder,
$$
       \mathbb E G X_i=\frac{\mathbb E |S|}{s}
             \ge\frac{(4/5)^{3/2}}{3\sqrt s}.
$$

To transfer the estimate to $Z_i$ we need to control the logarithmic tail without losing a factor of $\sqrt s$. Put $Y_i=\max(X_i,-5)$ and $R_i=X_i-Y_i$. The negative tail bound $\Pr(X_i<-t)\le e^{-t}/3$ gives $\mathbb E R_i^2\le2e^{-5}/3$. By symmetry again and independence of the centered residuals,
$$
   |\mathbb E G(R_i-\mathbb E R_i)|
        =\frac1s|\mathbb E G\sum_j(R_j-\mathbb E R_j)|
        \le\frac{\sqrt{2e^{-5}/3}}{\sqrt s}.
$$
Therefore
$$
        \mathbb E G(Y_i-\mathbb E Y_i)
             \ge\frac{(4/5)^{3/2}/3-\sqrt{2e^{-5}/3}}{\sqrt s}
             >\frac{0.16}{\sqrt s}.                           \tag{2}
$$

Condition on all coordinates except $i$. The event $G=1$ consists of the largest values of $Z_i$, an arc centered at zero with a conditional length $u\in[0,1]$. Integrating the cosine gives
$$
       \mathbb E_i G Z_i=2\sin(\pi u)/\pi.
$$
On the same section $\mathbb E_i G(Y_i-\mathbb E Y_i)$ is at most $2u(1-u)$ times the range of $Y_i$, hence at most $12u(1-u)$. Indeed it is twice the probability product times the difference of the two conditional means. The inequality $\sin(\pi u)\ge\pi u(1-u)$ follows from the cubic Taylor lower bound for $u\le1/2$ and symmetry. Consequently (2) gives $\mathbb E G Z_i>1/(40\sqrt s)$.

## 3. Transfer to an arbitrary odd modulus after trial division

On uniform residues $a\bmod N$, $\theta_i=[2aE_i]_N/N$ are independent uniform grids of orders $m_i$. Replace the continuous coordinates by their grids one at a time in $G Z_i$. On every one-variable section, $G$ has variation at most 4 because the positive region is an arc. This remains true when the threshold excludes an isolated equality point. The cosine has variation 4 and both factors are bounded by 1. Thus the product has variation at most 8. The grid replacement costs at most $8/m_j$ on coordinate $j$. Setting the answer to zero on nonunits costs at most $\sum_{p\mid N}1/p$. Together these changes cost at most
$$
                      \frac{9s}{4096b^2}
                            < \frac1{200\sqrt{s}},
$$
using $s\le b$. This proves (1).

A pointwise approximation guarantee on the modulus is unnecessary for finding a split. Suppose a bounded real function $B'$ differs from $B$ on at most $1/40000$ of the inputs. Then $\|B'-B\|_2\le1/100$ if $|B'|\le1$. By Parseval and the triangle inequality the vector of coefficients of $B'$ at $2E_i$ has Euclidean norm at least $1/100$. At least one coefficient has magnitude at least $1/(100\sqrt s)$. Uniformly small mean square error gives the same implication. This statement uses the **uniform** distribution and differs from the weighted guarantee in note 49.

## 4. An explicit randomized search for large coefficients

This is an instance of significant Fourier coefficient recovery. For background see [Galbraith, Laity and Shani, *Finding Significant Fourier Coefficients*](https://arxiv.org/abs/1607.01842). The following short search is sufficient for this measurement. It requires no factorization of the frequency group order.

For a real function $H$ with $|H|\le1$ choose a dyadic $M$ and centers $\xi_j=(j+1/2)/M$, $0\le j<M$. Use independent uniform $a\bmod N$ and $u,v\in\{0,\ldots,M-1\}$. Define
$$
       D_M(j)=\mathbb E\,H(a)H(a+u-v)\cos(2\pi\xi_j(u-v)).
$$
By evenness of the power spectrum for real functions and orthogonality in $a$,
$$
       D_M(j)=\sum_k|\widehat H(k)|^2
           \left|\frac1M\sum_{u=0}^{M-1}e((k/N-\xi_j)u)\right|^2.
$$
Each score is nonnegative. Summing over all $j$ gives $\sum_k|\widehat H(k)|^2\le1$ by orthogonality on the $M$-point grid, including when $M>N$. If $k/N$ lies in the dyadic cell $[j/M,(j+1)/M)$, the geometric sum has magnitude at least $2/\pi$ by the sine chord bound.

To recover every $|\widehat H(k)|\ge\gamma$ start with the whole interval and bisect surviving cells. Estimate the scores of the children with error at most $\gamma^2/16$ and retain estimates at least $\gamma^2/4$. Every designated cell survives, and fewer than $6/\gamma^2$ cells survive at any level because each true score retained is at least $3\gamma^2/16$. Enforce this bound also on failed trials by restarting if exceeded. At $M=2^b>N$, the nearest integer to $N\xi_j$ is the designated frequency in any surviving cell containing it. Check gcds. With accurate estimates this takes $O(b/\gamma^2)$ cells.

For example allocate at most $J=\lceil 16b/\gamma^2\rceil$ cell estimates. Use $\lceil 16384J/\gamma^4\rceil$ fresh samples per cell. The variance is at most 1 before averaging, so Chebyshev and the union bound limit the probability of any sampling error above $\gamma^2/32$ to $1/16$. Conditional on earlier outcomes this estimate is unchanged. Approximate each cosine within $\gamma^2/32$. The entire computation is polynomial when $1/\gamma$ is polynomial, provided $H$ is efficient. Using bounded independent noisy responses also works for their mean function if the two calls in a product use independent coins.

With the exact bit take $\gamma=1/(50\sqrt b)$. All primary complements appear on a successful search. With the stated corruption use $\gamma=1/(100\sqrt b)$ for at least one split. Thresholds and sample sizes can be implemented from the rational value of $\gamma^2$. Verify every split, and check primality of the final pieces. This is an expected polynomial-time oracle procedure with verified outputs. The public-grid reduction in note 49 is deterministic.

## 5. A caution about small inputs

The condition on the prime sizes matters for (1). At $N=15$ the coefficient at the designated frequency for $m_i=3$ is zero with the convention of this note. The other component is still visible. The finite tests in [note 51](51-grid-experiments.md) explore much smaller primes, using empirical settings, and record missed frequency tracks as well as successful splits.
