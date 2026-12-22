# The sharp size of a temporary implication at every copy budget

**Graviterra** · Independent composition

[Research guide](CONVEXITY.md) · [Discrete Helly formulation and exact small budgets](FINITE-HELLY.md) · [The central window and larger budgets](FINITE-THRESHOLD.md) · [Lean upper bound](lean/README.md)

How many alternatives can be essential at once in making **one** additional label invisible? Write $H(d,N)$ for the largest such number with $d$ additive real probes on all nonempty words through budget $N$. Every rival is required to be indispensable for hiding the label. The score table and the number of labels may depend on $d,N$. The answer is unchanged if we require every rival to be a strict winner over all other labels on some word within the budget, leaving only one nontrivial implication.

## 1. A uniform asymptotic formula

Define the number of nonempty parity patterns affordable at this budget by
$$
 P(d,N)=\sum_{j=1}^{\min(d,N)}\binom dj .
$$
Then
$$
 \boxed{\displaystyle
 \lim_{d\to\infty}\ \sup_{N\ge1}
       \left|1-\frac{H(d,N)}{P(d,N)}\right|=0.} \tag{1}
$$
In fact the error is $O(d^{-1/3}(\log d)^{4/3})$ uniformly. The [adaptive construction](FINITE-ADAPTIVE.md#5-uniform-relative-error) improves this rate to $O(d^{-1/3}(\log d)^{2/3})$. This is a relative estimate. It includes budgets where the available patterns are a vanishing fraction of all subsets, as well as budgets much larger than the number of probes.

* For fixed $N$, $H(d,N)\sim d^N/N!$. Finer terms can already depend on hypergraph extremal numbers, as in [the four-slot identity](FINITE-HELLY.md#2-parity-and-the-top-two-layers).
* If $N/d\to\alpha\in(0,1/2)$, then
$$
 H(d,N)\sim\frac{1-\alpha}{1-2\alpha}\binom dN .
$$
  Indeed the ratios of successively smaller layers converge to $\alpha/(1-\alpha)$ and are bounded above by a constant less than one.
* If $N=d/2+s\sqrt d+o(\sqrt d)$, then $H(d,N)/2^d\to\Phi(2s)$ for the standard normal distribution function $\Phi$. For $(N-d/2)/\sqrt d\to+\infty$ this ratio tends to one. See [the sharper estimates in this range](FINITE-THRESHOLD.md).
* At **unlimited** budget the answer is exactly $d$. In the [free-leaf realization](FINITE-HELLY.md#1-reduction-to-empty-polytopes), every example with more than $d$ premises eventually becomes the identity.

A fixed finite score table stabilizes after finitely many copies. In $H(d,N)$ we can select a new table at each budget. This difference in quantifiers explains why the maxima behave so differently. Even if the unique nontrivial rule must vanish at exactly $N+1$, [the same relative asymptotics hold](ABRUPT.md).

## 2. The geometric step

Let $S_{d,N}$ consist of all frequency vectors $c/\sum c_i$ of nonzero nonnegative integer counts of sum at most $N$. By [the empty-polytope equivalence](FINITE-HELLY.md#1-reduction-to-empty-polytopes), $H(d,N)$ is the maximum number of points of $S_{d,N}$ that are in convex position and whose convex hull contains no other point of $S_{d,N}$. The [parity injection](lean/TetraStereo/Replication/Parity.lean) gives $H\le P$.

Here is how to keep many layers of the parity count at once. Choose an integer $L$ with $1\le L<N/2$ and assume $N\le d$. Consider supports $A$ with $N-L\le |A|\le N$ and their barycenters $p_A=\mathbf1_A/|A|$. Fix a collection of subsets of $[d]$ called blocks. Keep a support $A$ if

1. $A$ meets every block, and
2. for each $S\supseteq A$ with $|S|\le N$, **some block meets $S$ in exactly one element**.

The block may depend on $S$. All retained barycenters form an empty polytope in the sense just stated.

Indeed suppose a frequency is a convex combination of retained barycenters with positive coefficients. Let $S$ be the union of their supports. Nonnegativity makes it the support of the frequency, so $|S|\le N$. Every coordinate is at most $1/(N-L)<2/N$. An allowed word realizing this frequency therefore has only zero and one counts, and its frequency is $p_S$.

Apply condition 2 to $S$ using any one support in the combination. By condition 1, the unique element of $S$ in that block occurs in **every** contributing support. Its coordinate in each summand is $1/|A|\ge1/|S|$, with strict inequality for every proper support. Its average is exactly $1/|S|$, so every summand equals $p_S$. This proves emptiness and extremality together.

## 3. Keeping almost every support

Assume $N<d/2$. Put
$$
 \theta=\frac N{d-N+1},\quad \lambda=1-\theta,\quad
 p=\lambda/2,\quad q=1-p.
$$
Draw $M$ independent blocks. Within a block include each coordinate independently with probability $p$. Use
$$
 M=\left\lceil\frac{(L+3)\log(d+1)}{(N-L)p\,q^{N-1}}\right\rceil .
$$
The number of blocks may be large. This is an existence proof.

For each fixed $S\supseteq A$ with $s=|S|\le N$, one block meets $S$ exactly once with probability $spq^{s-1}\ge (N-L)pq^{N-1}$. Hence the probability that no block works is at most $(d+1)^{-(L+3)}$. There are at most $(d+1)^L$ possible supersets of $A$ of size at most $N$, by recording the added coordinates in at most $L$ positions and padding with a blank symbol. Thus condition 2 fails with probability at most $(d+1)^{-3}$ for each $A$ in the band.

For condition 1, a union bound gives a failure probability of at most $Mq^{|A|}$. **Average** this bound over all nonempty subsets of size at most $N$. For a uniform random such subset $A$, let $D=N-|A|$. Shifting each binomial layer up by $j$ positions gives $\Pr(D\ge j)\le\theta^j$, since each downward step multiplies the layer size by at most $\theta$. Thus
$$
 \mathbb E q^{-D}
 =1+\sum_{j\ge1}p q^{-j}\Pr(D\ge j)
 \le1+\frac{p\theta}{q-\theta}\le2.
$$
The chance of missing the band entirely is at most $\theta^{L+1}$. Use the same random blocks for all supports. By linearity of expectation some choice loses at most this total fraction of all supports,
$$
 \begin{aligned}
 0\le 1-\frac{H(d,N)}{P(d,N)}
 &\le\theta^{L+1}+2Mq^N+(d+1)^{-3}\\
 &\le\theta^{L+1}+
 \frac{2q(L+3)\log(d+1)}{(N-L)p}+2q^N+(d+1)^{-3}.
 \end{aligned} \tag{2}
$$
The argument does not require the survival of different supports to be independent.

## 4. Proof of the uniform limit

First consider any sequence along which $N/d$ has an extended real limit.

* At limit zero the top layer alone suffices. Take all $N$-set barycenters. Their supports make this an empty polytope, and their fraction of $P(d,N)$ is at least $1-\theta$.
* At any limit strictly between zero and $1/2$, use $L=\lceil\log(d+1)/\lambda\rceil$ in (2). All errors tend to zero.
* At limits at least $1/2$, including infinity, use [the asymmetric cube estimate](FINITE-THRESHOLD.md#3-relative-accuracy-and-exponential-tails).

Every sequence has such a subsequence. In particular a sequence violating uniform convergence would have a subsequence still violating it with a limiting budget ratio, a contradiction. This proves (1).

## 5. An explicit rate

All constants here are absolute. Let $a=(\log d/d)^{1/3}$ and take $d$ sufficiently large.

* For $N\le\sqrt d$ the top layer gives error $O(d^{-1/2})$.
* For $\sqrt d<N<d/2-ad$, take $L=\lceil\log(d+1)/\lambda\rceil$. Then $L<N/2$ and $\theta^{L+1}\le(d+1)^{-1}$. The other errors in (2) are $O((\log d)^2/(N\lambda^2))$, using $q^N\le e^{-N\lambda/2}$. For $N\le d/4$ this is $O((\log d)^2/\sqrt d)$. For larger $N$ in this interval it is $O((\log d)^2/(d a^2))=O(a\log d)$. In particular when $N/d\to\alpha\in(0,1/2)$ the bound improves to $O_\alpha((\log d)^2/d)$.
* For $N\ge d/2-ad$, write $B(d,N)=1+P(d,N)$, the sum including index zero. With $r=\lceil\log_2 d\rceil$, [inequality (5) of the central-window proof](FINITE-THRESHOLD.md#2-the-binomial-comparison) and its coin coupling give
$$
 H(d,N)\ge(1-2^{-r})B(d,N-2r+2)-2^{r-1}.
$$
  For $N\ge d/2$, each layer contributes $O(d^{-1/2})$ of $B(d,N)$. For $d/2-ad\le N<d/2$, the largest included layer contributes $O(a)$ of $B(d,N)$. Indeed, in the top $\lfloor 1/a\rfloor$ included layers the successive downward ratios $j/(d-j+1)$ are all at least $1-Ca$ for an absolute $C$, since $1/a\le ad$. All these layers have size at least a constant times the top layer. Their number gives the claimed bound. Deleting $2r-2$ layers therefore costs at most $O(a\log d)$ relatively. The additive term is negligible since $B(d,N)$ grows exponentially here, for instance by including all subsets of the first $\lfloor d/4\rfloor$ coordinates.

This proves the stated error estimate. It is an upper bound on the approximation error. Exact values at general finite $d,N$ remain a separate problem.

## 6. Evidence

The [Lean replay](lean/README.md) verifies the upper bound including the dependence on the budget. The empty-polytope constructions, probabilistic selection, uniform equivalence and rate are written proofs. The coin distribution arises by counting parity classes of words. No Gaussian law for the data or randomness in the measured scores is assumed.
