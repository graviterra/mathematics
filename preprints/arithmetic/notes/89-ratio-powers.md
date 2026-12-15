# The rational ratio already has the required positivity

Research derivation • 14 December 2026

There is a shorter version of [note 87](87-log-powers.md). It keeps the same sampling bound and precision and needs only rational arithmetic. The logarithm helped identify the positive measure. It can now be omitted because the mixed terms in a different expansion are all positive and lie in the tail controlled by [note 86](86-positive-moments.md).

## 1. A direct expansion

Let $M>1$ be the odd residual, $R_p=p^e$ for $p^e\parallel M$, $D=\min_p R_p$. Then
$$
 \frac{I(M^{j+1})}{I(M^j)}
   =\prod_{p\mid M}\frac{1-p^{-1}R_p^{-j-1}}{1-p^{-1}R_p^{-j}}
   =\prod_{p\mid M}\left(1+(1-R_p^{-1})
                           \sum_{h=1}^\infty p^{-h}R_p^{-hj}\right).
$$
Subtract one to get moments at $t=\prod_{p\mid M}R_p^{h_p}$ with $h_p\ge0$ and not all zero. The weight is
$$
                   a_t=\prod_{p:h_p>0}(1-1/R_p)p^{-h_p}.
$$
Each location has a unique tuple by unique factorization. These weights are at most one, and the weight at $D$ is at least $2/(3D)$. All locations except the individual blocks are at least $D^2$. The expansion is absolutely convergent for the positive exponents used here. This proves case B of the positive moment lemma directly.

For squarefree $M$ the weight is $\varphi(t)/t^2$. The link to the gcd sums of note 86 is then exact:
$$
            \frac{I(M^{j+1})}{I(M^j)}
           =\sum_{\operatorname{rad}(t)\mid M}\frac{\varphi(t)}{t^{j+2}}
           =\lim_{h\to\infty}F_{j+2}(M^h).
$$
Every admissible $t$ divides a sufficiently high power of $M$. Monotone convergence of nonnegative sums justifies the limit. No approximation to the limit is needed in the rational-ratio decoder.

## 2. Error and complexity

Use the original table and divide out the known blocks as in note 87. For $Q=2^{10b+7}$ suppose both the numerator and denominator of a ratio have absolute errors at most $\epsilon=1/(32Q)$. Write the true ratio as $A/B$ with $B\ge1$. Since the ratio is less than two by section 3 of note 87,
$$
        \left|\frac{\widetilde A}{\widetilde B}-\frac AB\right|
                    \le\frac{(1+A/B)\epsilon}{1-\epsilon}
                    \le4\epsilon.
$$
Subtract one and round to the nearest multiple of $1/Q$. The error is less than $1/Q$. Apply the same integer matrix comparisons and bisection as before. All the results of [the abundance reduction](88-abundance.md) follow without approximating any logarithm.

## 3. Checks

The [ratio tests](ratio-powers.csv) repeat all 1,545 recoveries with the same inputs and perturbations as the logarithm tests. All 35,988 rounded entries were compared against the actual rational ratios after removing the known blocks. Every reconstructed prime power agreed. Replacing the logarithmic recovery with this rational version in all six [abundance simulations](abundance-bit.csv) gave the identical result table, including the number of matrix comparisons. The generation of the abundance bits still uses supplied factors in those simulations.
