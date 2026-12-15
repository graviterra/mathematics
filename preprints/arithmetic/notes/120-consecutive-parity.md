# Factoring from the parity of even-length runs of consecutive integers

Research derivation with Astra Ultra • 14 December 2026

Consider one function of one odd positive integer $n$.

$$
 E(n)=\#\{\text{representations of }n\text{ as a sum of an even number of consecutive positive integers}\}\pmod 2 .
$$

**Theorem.** If $E$ is computable in deterministic polynomial time, every positive integer can be factored in expected polynomial time by a classical algorithm that verifies every split. Thus the same hypothesis gives a zero-error randomized algorithm of expected polynomial time for the original two-index question. The queries have linear bit length. There is no restriction on repeated prime factors.

This reduces the needed answer to one bit with a fixed geometric cutoff. The difficult remaining step is the generator of the bit. The direct implementations in the checks use known divisors. [Note 121](121-divisor-hull.md) gives a deterministic reduction on a family allowing a growing number of factors.

## 1. Three descriptions of the bit

A run starting at $c+1$ of length $2a$ sums to $a(2c+2a+1)$. For odd $n$ the quotient $n/a$ of a divisor is odd. Thus
$$
 E(n)=\sum_{\substack{a\mid n\\2a^2<n}}1\bmod2
      =[Z^n]\sum_{a\ge1}\frac{Z^{a(2a+1)}}{1-Z^{2a}}\bmod2 .
$$
This starting correspondence is classical. See [Robert Guy, *Sums of Consecutive Integers*](https://www.fq.math.ca/Scanned/20-1/guy.pdf). Equivalently define $J(t)$ as the number modulo two of ordered positive pairs $ab\le t$ with $b\ge2a$. Then $E(n)=J(n)-J(n-1)\bmod2$ for odd $n$, and
$$
 J(t)=\sum_{a\le\sqrt{t/2}}\lfloor t/a\rfloor-\lfloor\sqrt{t/2}\rfloor^2\bmod2 .
$$
Each row subtracts the first $2a-1$ entries. The square term accounts for changes of the cutoff as well.

There is a further connection to a central coefficient unrelated to the original dyadic binomial. [Kassel and Reutenauer, Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/1610.07793#page=3), identify the central coefficient $a_{n,0}$ of their polynomial $P_n$ with the number of divisors in $(\sqrt{n/2},\sqrt{2n}]$. By reflection of divisors,
$$
                2 E(n)\equiv\tau(n)-a_{n,0}\pmod4 .
$$
For odd $n$ neither endpoint is integral. In the randomized reduction below we can arrange $4\mid\tau(n)$ for every query. The **second least significant bit** of that single central coefficient therefore also suffices.

## 2. Restoring a movable cutoff with two queries

Remove factors of 2 and 3. Write $M>1$ for a remaining odd input prime to 3. Let $B=3^r$, $r\ge2$, and let $R$ be any odd integer coprime to 3. Define $T=\sqrt{RB/2}$. Pair the divisors with powers $3^j$ for $1\le j\le r-1$ of $RB$ with the divisors with powers $3^{j-1}$ of $RB/9$. Division by three preserves the comparison, because the second cutoff is $T/3$. Thus
$$
 E(RB)\oplus E(RB/9)
      =\sum_{d\mid R}([d<T]+[d<T/B])\bmod2 .                      \tag{1}
$$
Here and below $\oplus$ is XOR.

Write $F_M(u)$ for the parity of the number of positive divisors of $M$ at most $u$, with $F_M(0)=0$. For $1\le K<M$ take $B$ the first power of three at least $M^5$ and choose a prime $A$ in the interval
$$
        \frac{2MB}{(K+3/4)^2}< A <\frac{2MB}{(K+1/4)^2}.          \tag{2}
$$
It exceeds $M$. Apply (1) with $R=MA$ and put $x=\sqrt{2MB/A}$, so $K+1/4<x<K+3/4$. The four possibilities for the power of 3 and the presence of $A$ give the cutoffs for divisors of $M$.

| Factor multiplying the divisor of $M$ | Cutoff | Contribution |
|---|---|---|
| $1$ | $T$ | $\tau(M)$ |
| $A$ | $x/2$ | $F_M(\lfloor K/2\rfloor)$ |
| $B$ | $M/x$ | $\tau(M)-F_M(K)$ by reflection |
| $AB$ | $1/\sqrt{2AB/M}$ | zero |

Consequently the two bits give $F_M(K)\oplus F_M(\lfloor K/2\rfloor)$. Repeated halving until zero needs $O(b)$ queries to get any $F_M(K)$. If $M$ is nonsquare, both queried divisor counts are multiples of four because the factors $M,A,3^j$ are coprime, $\tau(M)$ is even and $\tau(A)=2$.

For the complexity, the left endpoint $x_0$ of (2) exceeds $2M^4$. The interval has length $\gg x_0/K\gg x_0^{3/4}$ and upper endpoint at most a constant times $x_0$. The classical [prime number theorem for short intervals, Huxley's range as stated on page 83](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C5534F28D72BA272E7494FC497339C36/S1446788709000020a.pdf/prime-numbers-in-intervals-starting-at-a-fixed-power-of-the-integers.pdf#page=1) suffices. Sampling uniform integers in this interval and checking primality gives a prime in $O(\log M)$ expected trials for all sufficiently large inputs. Both endpoints are rational, so sampling needs only integer arithmetic. The arguments of $E$ are below $18M^{12}$.

One can avoid a starting-length convention by testing successive longer powers $B=3^r$ after bounded batches of trials at each scale. Use batches of $(b+r)^2$ trials, with [deterministic primality testing](https://doi.org/10.4007/annals.2004.160.781). Beyond the asymptotic threshold the failure probability per batch is exponentially small in $b+r$. This has expected polynomial bit cost. The uniform linear-length version uses direct trial division on the finitely many small original lengths. Generation by first testing successive integers starting at an endpoint is only a finite control. A short worst-case gap to the next prime of polynomial size in $b$ was never assumed.

## 3. Why one odd prefix is sufficient

An odd number of proper divisors greater than one at most $K$ means $F_M(K)\oplus1=1$ for $1\le K<M$. Compare with the zero answer at 1 after excluding 1. Bisect, keeping the endpoints with different bits. Monotonicity is unnecessary. Adjacent endpoints with different answers identify a divisor. Test it by division and recursively split both sides. Perfect powers can be recognized and reduced to their base by integer roots, and primes by primality testing.

For a nonsquare with $\tau(M)$ divisible by four, the cutoff $\lfloor\sqrt M\rfloor$ works because $\tau(M)/2-1$ is odd. In general that parity can be zero, for example at $M=175$ whose proper divisors below the square root are 5 and 7. Sampling individual divisors or individual integer cutoffs uniformly has no immediate polynomial guarantee. The next argument uses the geometry of their *logarithms*.

## 4. Projecting two pairings onto a circle

Suppose $M$ is nonsquare and has at least two distinct primes. Put $L=\log_2 M$. There exists a prime $p$ with odd exponent. The following proof uses it without requiring the algorithm to know it. Set $\ell=\log_2 p$, let $k$ be the nearest integer to $L/\ell$, and put $\Delta=|L-k\ell|$. Then $1\le k\le b$, $0<\Delta<\ell/2$. Equality at either end would make $M$ a prime power.

Use the divisor logarithms as vertices of a graph with two matchings.

* The first matching pairs each divisor whose $p$-exponent is even with its product by $p$. This is a perfect matching by the odd exponent of $p$ in $M$. Every edge has length $\ell$.
* For the second matching discard $1,M$, sort the remaining divisors, and pair consecutive entries starting at the first. The union $U$ of these closed log intervals is exactly the odd proper-prefix region except for choices at the endpoints.

Allow parallel edges. All degrees are two except the endpoints 0 and $L$, which have degree one. They are joined by a path. Project it onto the circle of circumference $\ell$ by making each first-matching edge stationary, since its endpoints coincide on the circle. The images of the other edges connect zero to $L\bmod\ell$. In particular they cover at least one of the two intervening arcs. Each possible arc contains a segment of length $\Delta$ starting at zero in one direction. This gives
$$
 \operatorname{length}\left(
 U\cap\bigcup_{j=0}^{k}[j\ell-\Delta,j\ell+\Delta]\right)\ge\Delta .     \tag{3}
$$
Indeed representatives of that segment in $[0,L]$ are within $\Delta$ of some $j\ell$, and $(k+1)\ell-\Delta>L$. Projection cannot increase total length. Each center in (3) moves by at most $\Delta$ if replaced by $jL/k$. No divisor-count factor is lost. This last point is important when the number of divisors grows faster than any polynomial in $b$.

## 5. Sampling at finite precision

If $\Delta\ge1/32$, choose $s$ uniformly from $0,\ldots,b-1$ and sample $x=2^s(1+u)$ with $u$ uniform on $[0,1)$. The log density on $[0,L]$ is at least $(\log 2)/b$ with the natural logarithm in this constant. Equation (3) gives success probability $\gg1/b$.

If $\Delta<1/32$, then $p^k<2M$ and the mean value theorem gives $\Delta\ge 1/(2M\log 2)>2^{-b-1}$. Guess $k\le b$ and a dyadic $D$ with $\Delta\le D<2\Delta$, trying the powers $2^{-r}$ through $r=b+1$. For the correct guesses take $j$ uniform in $0,\ldots,k$ and
$$
                 x=M^{j/k}(1+t),\qquad -8D\le t<8D
$$
with $t$ uniform. This covers each log neighborhood of radius $2\Delta$ in (3) after the center change. Its density for the selected neighborhood is at least $(\log 2)/(32D)$ since $8D<1/2$. The resulting mixture therefore has probability $\gg1/b$ of hitting $U$. Use only $D<1/16$, and discard $x$ outside $[1,M)$. The uniform choice can be replaced in each interval by a grid of $2^{3b+10}$ equally spaced points sampled by random bits. Each monotone parametrization has at most $M$ component intervals of success, giving probability error at most $2M/2^{3b+10}$. For rational $1+t$ find $\lfloor x\rfloor$ by exact integer comparisons after taking the $k$th power. No real logarithms are needed by this sampler.

Loop over the global and local guesses, repeating until a valid split has been recovered. All the work per pass is polynomial. The successful scale gives polynomial expected repetitions for each nontrivial split. When a split is found, recurse with fresh parameters. The total number of nodes is at most twice the original bit length. The proof makes no assumption about uniformity of the residual factors.

## 6. Checks and scope

* [Direct run enumeration](consecutive-runs.csv) yielded 326,339 runs across 100,000 positive odd inputs below 200,000. Every count agreed with the geometric divisor condition. In the 75,503 cases with divisor count divisible by four, the second bit of the middle-divisor count gave the predicted parity.
* [The arc census](divisor-arcs.csv) examined 81,770 odd nonsquares with at least two distinct prime factors below 200,000. For 6,285 inputs the proper lower-half count was even. For every odd-exponent prime the projected intervals covered one or both required arcs, in 194,255 checks using integer comparisons.
* [The prefix simulation](consecutive-prefix.csv) used 25 inputs and every $1\le K<M$, totaling 6,302 cutoffs and 12,604 simulated run parities. Every recovered prefix matched explicit divisor counting. The simulation used known factors of the query arguments. It does not implement a fast run counter.

This is a reduction *to* parity of runs. It supplies no polynomial-time algorithm for that parity and does not establish an efficient reverse reduction from factorization to the restricted count on arbitrary inputs. The direct relation to the original goal is through factoring and [the valuation formula](01-signatures.md).
