# One row isolates the largest prime on almost all integers

Research derivation with adversarial review by Astra • 14 December 2026

The [original decoder](01-signatures.md) works for two distinct odd primes. For many primes the obstacle is coverage. We need an index at which **all but one** prime divide the coefficient. Here is a result for varying numbers and sizes of prime factors. The proof does not assume independent binary expansions, uniformly random primes in the input, or access to higher products of coefficients.

**Theorem.** Let $N$ be uniform on the $b$-bit integers. Remove all prime factors through $b^2$, with multiplicity, leaving $R$. With probability tending to one as $b\to\infty$ the following statements hold together.

1. $R$ is squarefree.
2. For every prime $q\mid R$ there is an integer $1\le j<\log_2 q$ such that $p\mid C_j$ for every prime $p\mid R$ smaller than $q$. Necessarily $q\nmid C_j$.
3. For **every** composite divisor $m\mid R$, one row of the original predicate at modulus $m$ is the signature of its largest prime. The row can be read with distinct indices by filling its diagonal with zero.

Consequently there is a deterministic polynomial-time oracle reduction from complete factorization on a set of integers of natural density one to the two-coefficient decision problem. All oracle moduli divide the original input, and all queries are legal at their actual modulus. There is never an incorrect factorization on the exceptional set. The procedure may report failure. The proof below gives an exceptional probability $O((\log\log b)^{-4})$ for sufficiently large $b$. The constants and onset in this estimate are very large.

**What remains open.** This result uses exact answers to the predicate. It does not evaluate them in polynomial time. It also does not prove a worst-case reduction for every input. A solver that is merely accurate on most uniformly chosen queries would need a separate argument, since divisors queried by this reduction have a different distribution.

## 1. The decoder and why a single index can suffice

On an odd squarefree modulus $m$ define $B=\operatorname{bitlength}(m)$ and $D_p$ as in [note 01](01-signatures.md) at length $B$. The row $([m\mid C_jC_i])_{i=1}^B$ is the bitwise AND of the words $D_p$ over the primes $p\mid m$ missed by $C_j$. An empty AND is all ones. If $q$ is the largest prime in $m$, statement 2 makes this row $D_q$. This reasoning works simultaneously for all subsets of the primes of $R$.

Try all rows. In a trial row set the omitted diagonal to zero, skip a zero word and decode any nonzero word $d$ by
$$
 \max\left(
   \text{least odd integer at least }2^B/(d+1),\
   \left\lfloor m/\lceil md/2^B\rceil\right\rfloor
 \right).
$$
Test proper divisibility. The true row has zero on its diagonal and returns $q$. A different verified proper split works too. Recurse on both parts, using deterministic primality testing at the nodes as in [note 04](04-selected-products.md). On a composite with no hit, return failure. There are $O(b)$ nodes and at most $O(b^3)$ queries. All computations outside the queries are polynomial time. Statements 1 and 2 are all that require a distributional argument.

## 2. A statement uniform over all recursion stages

An integer $d\ge1$ divides the random $N$ with probability at most $2/d$ by counting multiples below $2^b$. Thus a repeated prime above $b^2$ costs probability $O(b^{-2})$. For the rest of the proof we can work just with the set of prime divisors.

Use the parameters of [note 108](108-prime-averages.md), in particular
$$
 T=2^t,\qquad W=T/t^6,\qquad H=\lceil100\log_2 t\rceil,\qquad D=10000 .
$$
Work on a scale where $T\le b$ and look for targets $T\le\log_2 q<2T$. A residual target has $2T>2\log_2 b$, hence $t>\log_2\log_2 b$. We show that the probability of any failure on a scale is $O(t^{-6})$, uniformly in $b\ge T$. Summing over these $t$ proves the theorem, even with exponent 5 in place of 4. A statement with probability tending to one in every dyadic input block also gives natural density one by summing full blocks and bounding a final partial block by the entire corresponding exceptional count.

Use the public intervals $I=[a,a+W)$ starting at $a=T/2+lW$ for nonnegative integers $l$ with $a+W\le2T$. There are $O(t^6)$ intervals. Except with probability $O(t^{-6})$ there are no two distinct prime divisors with one log in $[T,2T)$ and the other's log within $5W$ of it. Indeed sum $2/(pq)$ and use (3) of note 108 first in the shorter interval and then over the scale.

For a target $q$ with $v=\log_2 q$ choose a grid start $v-3W\le a\le v-2W$. Every $j\in I$ is below $\log_2 q$ and all smaller prime divisors have log at most $a-W$. There is no need to find this particular $I$ during decoding. The following simultaneous estimates on the public intervals suffice.

For a given $I$ divide the primes needing attention into

* the set $S$ of **all** prime divisors in $T^2<p<2^{t^D}$,
* the primes in $t^D\le\log_2 p\le T/(4H)$,
* the primes in $T/(4H)<\log_2 p\le a-W$.

The first range can include already removed primes because $T\le b$. Extra coverage there is harmless. Call the three ranges small, middle and large in this proof. They are ordered for all sufficiently large $t$.

## 3. A common set of indices for the small primes

For a prime range with harmonic sum $A$, the probability of at least $k$ distinct prime divisors in it is at most $2A^k/k!$, by summing over unordered tuples. By (3) of note 108 the small range has $A=O_D(\log t)$. Choose a large fixed $K=K(D)$ so that $|S|\le K\log t$ except with probability $O(t^{-30})$. The entire large range up to $2T$ in log has harmonic sum $O(1+\log H)=O(1+\log\log t)$. The same bound with $k=\lfloor\log t\rfloor+1$ shows that at most $\lfloor\log t\rfloor$ such prime divisors occur except with probability $O(t^{-30})$. Here $\log$ without subscript denotes natural logarithm.

Let $\alpha_p=1/\log_2 p$ and $L=\lfloor\exp((\log t)^3)\rfloor$. Except with probability $T^{-1/4+o(1)}$ on the size-restricted sets, every nonzero integer vector with $|n_p|\le L$ satisfies
$$
            \left\|\sum_{p\in S} n_p\alpha_p\right\|_{\mathbb R/\mathbb Z}
                              > T^{-1/4}.                         \tag{1}
$$
To prove this, sum over ordered tuples of distinct primes and nonzero frequency vectors. Hold all but one coordinate with nonzero frequency $n$ fixed. In $u=\log_2 p\in[2t,t^D]$ the derivative of $n/u$ has magnitude at least $|n|/t^{2D}$. The bad set lies in $O(|n|)$ intervals of total length $O(T^{-1/4}t^{2D})$. Counting even all integers in their exponential images with weight $1/p$ costs $O(T^{-1/4}t^{2D}+L/T^2)$ by integral comparison. The other coordinates cost at most $(C_D\log t)^{|S|-1}$ and the number of frequency vectors and choices of length is $T^{o(1)}$. Use the bound $2/\prod p$ for divisibility. This proves (1).

Let $J=J(S,I)$ be the integers $j$ in $I$ with $0<\{j\alpha_p\}<w=1/(2t^D)$ for every $p\in S$. Each supplies an actual contribution since with $h=\lfloor j\alpha_p\rfloor\ge1$,
$$
              0<j-h\log_2 p<1,\qquad \lfloor2^j/p^h\rfloor=1 .
$$
Uniformly for all $I$ on (1) one has $|J|\ge T^{9/10}$ for sufficiently large $t$. For details use the periodic triangular function of height one supported on $[0,w]$, vanishing at the endpoints. Its mean is $w/2$. As a translate of the convolution of two intervals of length $w/2$, divided by $w/2$, its Fourier coefficients have absolute sum one and tail $O(1/(wL))$ beyond $L$. The absolute sum follows by evaluating the unshifted convolution of centered intervals at zero. In the product over $S$ the discarded tail is $O(|S|/(wL))$. Average over the integers in $I$. The geometric progression bound and (1) bound all nonconstant retained terms together by $O(T^{1/4}/W)$. Both errors are $o((w/2)^{|S|})$, since the main term is at least $\exp(-O_D((\log t)^2))$. The product is bounded by the indicator defining $J$. For $S$ empty use all integers in $I$.

## 4. Simultaneous coverage of the large prime divisors

Fix an admissible $S,I$ and any $k\le\lfloor\log t\rfloor$. Use the function
$$
          f(x)=\max(0,-\sin(2\pi x))^2,\qquad \mu=\int_0^1 f=1/4 .
$$
It is supported where the first power of $p$ gives a carry when $x=2^{j-1}/p$. It is continuously differentiable with piecewise bounded second derivative. Integration by parts twice gives absolutely summable Fourier coefficients and a tail $O(1/L)$ beyond $L$. Here use a **different** cutoff $L=\lfloor T\rfloor$.

For a tuple $\mathbf p$ in the large range write
$$
       Z(\mathbf p)=\frac1{|J|}\sum_{j\in J}
                             \prod_{i=1}^k f(2^{j-1}/p_i).
$$
Give each possible prime mass $1/p$ and denote the total mass by $A=O(1+\log H)$. For one $j$ the weighted sum of its wave is $\mu A+O((1+A)/T)$ by (2) of note 108. For a pair $j,j'$ at distance greater than $2+\log_2 T$, the weighted sum of the product of waves is $\mu^2 A+O((1+A)/T)$. Indeed each remaining nonconstant frequency
$$
                   z=h2^{j-1}+h'2^{j'-1},\qquad |h|,|h'|\le T,
$$
lies in the range of (2) in absolute value. The separation excludes a cancellation. For closer pairs use the trivial bound $A$. There are $O(|J|\log T)$ such ordered pairs.

Sum the square of $Z-\mu^k$ with product weights over **all** ordered tuples, allowing repetitions when taking this upper bound. Products then factor exactly in the expanded first and second moments. The constant terms cancel, giving
$$
 \sum_{\mathbf p}\frac{|Z(\mathbf p)-\mu^k|^2}{\prod_i p_i}
 \ll (C(1+A))^{2k+2}
           \left(\frac1T+\frac{\log T}{|J|}\right)
 \le T^{-9/10+o(1)}.                                              \tag{2}
$$
This uses counting measure with explicit weights, without normalizing by a possibly small $A$. If $Z<\mu^k/2$, the weight of the bad tuples is at most $4\mu^{-2k}$ times (2).

For distinct actual divisors in the tuple use $\Pr(\prod_{p\in S}p\prod_i p_i\mid N)\le 2/(\prod_{p\in S}p\prod_i p_i)$. We may now sum over all possible sets $S$ since their total reciprocal product weight is at most $\prod_{p\ \mathrm{small}}(1+1/p)=t^{O_D(1)}$. Summing also over $k,I$ costs $T^{o(1)}$. Thus outside an exceptional set of probability $T^{-9/10+o(1)}$, at least $\mu^k/2$ of the indices in each $J$ cover every actual large prime in the interval. Here $k$ is their actual count. This fraction exceeds $t^{-2}$ for sufficiently large $t$. The assertion is automatic at $k=0$.

## 5. Bounding the middle losses without an independence assumption

The factor $t^{O_D(1)}$ used at the end of section 4 would ruin the estimate (1) of note 108. Instead, consider the **exact** set $S$ of small prime divisors and a single middle prime $r$. This calculation does not also fix a tuple of large primes.

Let $\mathcal P$ be the whole small range. Write
$$
        B_S=\prod_{p\in S}\frac1p
                 \prod_{p\in\mathcal P\setminus S}(1-1/p).
$$
These weights sum to one over all subsets. Uniformly for $|S|\le K\log t$,
$$
 \Pr(S\text{ is exact},\ r\mid N)
       \ \le\ \frac{2B_S}{r}+ O\!\left(2^{-b}\exp(O_D(t^D\log t))\right).
                                                                    \tag{3}
$$
Indeed count multiples of $r\prod_{p\in S}p$ excluding all primes in $\mathcal P\setminus S$ by inclusion-exclusion truncated at an even integer $l$ just above $K'\log t$. The even truncation is an upper bound by the alternating binomial identity. Every divisibility probability is $1/d+O(2^{-b})$ for modulus $d$. There are at most $\exp(O_D(t^D\log t))$ terms. The truncated reciprocal sum differs from the product by at most $A_0^{l+1}/(l+1)!$ where $A_0=\sum_{\mathcal P}1/p=O_D(\log t)$, by the adjacent odd truncation. The product is at least $\exp(-2A_0)$. Choosing fixed $K'$ sufficiently large in terms of $D$ makes the error smaller than that product. This proves (3).

For each $I$ count the fraction of $J(S,I)$ spoiled by any middle prime divisor, setting the statistic to zero on inadmissible sets $S$. Bound the indicator of spoilage by the sum of the individual miss indicators. For each $S$ average (1) of note 108 over its own $J$. Then (3) and $\sum_S B_S=1$ bound the expected spoiled fraction by $O(t^{-39})$ plus an exponentially small error. Indeed the total number of sets used is $\exp(O_D(t^D\log t))$ and there are at most $2^{T/(4H)}$ middle primes, while $b\ge T=2^t$. No union over $j$ is needed in this average.

Markov's inequality and the $O(t^6)$ public intervals show that outside probability $O(t^{-30})$ the spoiled fraction in each $J$ is below $t^{-3}$. Section 4 supplies more than $t^{-2}$ good indices **in this same set**. At least one survives both tests and already covers the small primes. The close-pair exclusion in section 2 ensures all required smaller factors have been included. This proves statement 2, simultaneously at every recursion stage.

## 6. Finite checks and counterexamples

[The census](row-census.csv) used all 161,102 odd squarefree composites through 500,000 with **no** small-prime removal. It found 143,706 inputs with an index strictly before the largest prime's first digit covering all others. Allowing any index raised that number to 159,619. Some prime was isolated on 161,070 inputs. Trying the decoder on the full rows including true diagonal entries returned a proper divisor on 161,092. This last experiment allows all original queries. The proof needs only the off-diagonal entries on its guaranteed row.

For $54\,899=13\cdot41\cdot103$ the signatures are $0001001110111111$, $0000011000111110$, $0000001001111110$. The only full rows are the all-ones word and the common word 574. Neither decodes to a proper divisor. This disproves unconditional row recovery on squarefree inputs before trial division. It does not show failure of an arbitrary two-index algorithm.

[The separate sample](row-sample.csv) used 4,096 deterministic pseudorandom inputs of 24 through 80 bits with the stated trial cutoff. Of 1,728 composite residuals, one had a repeated factor and was set aside. All 1,727 remaining cases split completely using simulated off-diagonal answers. The stronger simultaneous early-index property held on 1,600. The simulation included 2,001 composite nodes. Known factors generated the bits and checked the answers. These small experiments do not verify an asymptotic density by themselves.

[Note 110](110-lifted-rows.md) examines all ten census failures using the original predicate on changed moduli. See [the replay guide](REPLAY.md) for the conventions.
