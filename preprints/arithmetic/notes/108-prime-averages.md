# Averaging dyadic digits at growing prime-power levels

Research derivation • 14 December 2026

The first and last possible contributions to a central binomial coefficient play different roles. For a large prime it is enough to ask for one digit of $1/p$. For a much smaller prime we can ask whether **all** of a block of digits, one per power $p^h$, are zero. This note bounds the latter event in a harmonic sum over primes. [Note 109](109-almost-all.md) uses both estimates to recover the factors of almost every integer given the original two-index predicate.

There is related analysis in [Ford and Konyagin, *Divisibility of the central binomial coefficient*, section 3](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf#page=6). They study divisibility with a varying central argument, including the density of $n^\ell\mid\binom{2n}{n}$. We need uniformity for a fixed dyadic argument at each test and exponents that can grow. Their dependence on the exponent range in the cited lemmas is a reason to give the estimates here explicitly. We follow the differencing and bilinear method of [note 31](31-reciprocal-phases.md). Background references are [Graham and Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf#page=8) and [Montgomery and Vaughan, chapter 17](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=68).

## 1. Parameters and claims

Let $t$ be a sufficiently large integer, $T=2^t$, $H=\lceil100\log_2 t\rceil$, $D=10000$, $W=T/t^6$ and $\kappa=t^{-9}$. All constants below are absolute. The large exponents make the uniform proof easier to check. They are not tuning advice for small tests. Use $e(x)=\exp(2\pi\mathrm i x)$.

**Middle primes.** For every integer $T/2\le j\le2T$,
$$
 \sum_{\substack{t^D\le\log_2 p\le T/(4H)\\p\nmid C_j}}\frac1p
                              \ll t^{-39}.                       \tag{1}
$$
Here and below $p$ is prime. A prime counted on the left must miss every possible contribution. We will use only $H$ of the contributions.

**Large primes.** For $T/2\le a\le2T$ and
$2^{a-2}\le |z|\le2^{2T} T^2$, on every interval $I$ in the range
$T/(4H)\le\log_2 p\le a-W$,
$$
             \left|\sum_{p\in I}\frac{e(z/p)}p\right|
                          \le \exp(-t^3).                          \tag{2}
$$
The interval may be empty. The wide frequency range allows the difference of two separated dyadic frequencies.

We use the elementary estimate
$$
         \sum_{v\le\log_2 p\le w}1/p\ll (1+w-v)/v,\qquad
         \sum_{v\le\log_2 p\le w}1/p\ll 1+\log(w/v)                \tag{3}
$$
for $2\le v\le w$. For each integer $u$ the primes in $(2^u,2^{u+1}]$ divide the central binomial at $2^{u+1}$ and have total log at most $2^{u+1}\log 2$. Sum the resulting $O(1/u)$ bounds. Unsubscripted logs in estimates may be taken natural.

## 2. A local exponential sum estimate with explicit uniformity

Take $P=2^v$ with $t^D\le v\le 2T$. Work on any interval $J$ in $[P,P(1+T^{-4})]$. Consider
$$
                  f(x)=\sum_{r=r_0}^{r_1} z_r x^{-r},
        \quad 1\le r_0\le r_1\le 3T,\quad z_{r_0}\ne0.
$$
Assume $|z_r|\le 2|z_{r_0}|$ for all later terms and
$$
               P^{4\kappa}\le F=|z_{r_0}|P^{-r_0}
                                 \le P^{9H}.                      \tag{4}
$$
Then uniformly in these data
$$
                   \left|\sum_{p\in J} e(f(p))\right|
                              \le P\exp(-t^5).                    \tag{5}
$$

We give details because replacing a fixed power by a growing one inside an unspecified constant could invalidate (1).

### The integer sums needed

Take $s=64H$. An inner sum is over an interval contained in $[M,2M]$ or an interval of comparable scale, with $M\gg P^{1/2}$ and $M\ll P$. The phase $g$ has one of two forms.

* $g(x)=f(lx)$ on $lx\in J$. Use $F'=F$.
* $g(x)=f(l_1x)-f(l_2x)$ on the intersection $l_i x\in J$, with $l_i\asymp L$ and $|l_1-l_2|\ge L P^{-\kappa}$. Use $F'=F|l_1-l_2|/L$.

Only nonempty intersections matter. In both cases $P^{2\kappa}\le F'\le P^{10H}$ for large $t$. Throughout the summation interval the derivative of order $s+2$ has constant sign, with
$$
 T^{-C(s+2)} F'M^{-s-2}
     \le |g^{(s+2)}(x)|\le T^{C(s+2)} F'M^{-s-2}                 \tag{6}
$$
for an absolute $C$. Indeed the derivative multiplier is the product of $s+2$ rising factors from $r$, times $x^{-s-2}$. The factor $(lx/P)^{-r}$ is between $1/2$ and 1. In the difference case the difference of the two normalized factors has magnitude comparable to $r|l_1-l_2|/L$ by the mean value theorem on this short interval. The leading term dominates all others together since their relative sum is at most $T^{O(s+2)}\sum_{u\ge1}P^{-u}=o(1)$. These estimates also apply to intervals of length less than one by the trivial sum bound when needed.

Put
$$
            K=\left\lfloor M(P^{\kappa/2}/F')^{1/s}\right\rfloor.
$$
Here $P^{1/4}\le K\le M$ for large $t$, since $10H/s=10/64$. Write $S$ for the sum of $e(g(n))$ on the interval and $S_{\mathbf d}$ for the sum after taking $s$ forward differences with positive integer steps $d_1,\ldots,d_s\le K$, on the common overlap. Repeated Cauchy–Schwarz gives
$$
 (|S|/M)^{2^s}\le C_0^{2^s}
 \left(K^{-1}+ K^{-s}\sum_{\mathbf d}|S_{\mathbf d}|/M\right).    \tag{7}
$$
For the one-step inequality, extend the summand by zero, average its first $K$ translates and apply Cauchy–Schwarz on an interval of length $O(M)$. The diagonal is $O(1/K)$ after normalization and the off-diagonal is bounded by a constant times the mean absolute normalized correlation. Iterate by squaring and bounding the square of each mean by its mean square. Constants are bounded by $C_0^{2^s}$ for an absolute $C_0$, since the interval lengths never increase.

The second derivative of the differenced phase is the integral of $g^{(s+2)}$ over the shift box. There is no sign cancellation. With $B_{\mathbf d}=\prod_i(d_i/K)$, its magnitude lies between
$$
 P^{\kappa/2-\kappa/20} B_{\mathbf d}/M^2
      \quad\text{and}\quad
 P^{\kappa/2+\kappa/20} B_{\mathbf d}/M^2 .
$$
Here the rounding of $K$ costs at most $2^s$ and $T^{O(s+2)}2^s\le P^{\kappa/20}$ for all sufficiently large $t$. The second derivative estimate for $\lambda\le|g''|\le A\lambda$ is $O(M A\sqrt\lambda+1/\sqrt\lambda)$ on an interval of length $O(M)$. Applied to these bounds, it gives
$$
       |S_{\mathbf d}|/M\ll P^{\kappa}/M+
                                  P^{-\kappa/5}B_{\mathbf d}^{-1/2}.
$$
The mean of $B_{\mathbf d}^{-1/2}$ is at most $2^s$. Equations (6)–(7) therefore give a normalized bound $\ll P^{-\kappa/(6\cdot2^s)}$. Since $2^s\le2^{64}t^{6400}$ and $\log P\ge(\log 2)t^{10000}$, this is at most $\exp(-t^{10})$ for large $t$.

### From integer sums to primes

For clarity, $*$ here denotes Dirichlet convolution, $\mu$ the Möbius function, $\Lambda$ the von Mangoldt function, and subscripts cut off a function on its integer argument. Use $U=V=\lfloor P^{1/4}\rfloor$ in
$$
 \Lambda=\Lambda_{\le V}+\mu_{\le U}*\log
    -\mu_{\le U}*\Lambda_{\le V}*1+(\mu_{>U}*1)*\Lambda_{>V}.
$$
The identity follows from $\Lambda=\mu*\log$ and $\log=1*\Lambda$. The first term is absent. For the next two terms group the outer variable up to $UV$ and apply the first integer estimate at scale $P/l$. Partial summation handles the log, the outer coefficients are bounded by $1$ or $\log l$, and the total is $O(P(1+\log P)^3\exp(-t^{10}))$.

For the last term split the two variables dyadically and use the longer scale $M$ for the inner difference estimate, with $ML\asymp P$, $L\gg P^{1/4}$. Both coefficient sequences have sums of squared absolute values $\ll X(1+\log P)^3$ on intervals of scale $X$. For the divisor bound used here, expand $\sum_{n\le X}\tau(n)^2$ over pairs of divisors, bound the count by $X/\operatorname{lcm}(d_1,d_2)$, and sum after removing the common gcd.

Remove the coefficients on the $M$ side by Cauchy–Schwarz and expand over pairs $l_1,l_2$ on the $L$ side. At distances below $LP^{-\kappa}$ the sum of absolute coefficient products is $O((1+LP^{-\kappa})L(1+\log P)^3)$ by Cauchy–Schwarz at each distance. Use the trivial $O(M)$ bound there. At all remaining distances the second integer estimate gives $M\exp(-t^{10})$. Thus the squared normalized bilinear sum is
$$
       \ll (1+\log P)^6
               (1/L+P^{-\kappa}+\exp(-t^{10})).
$$
The dyadic subdivisions, partial summation to remove the prime log weight, and prime powers of exponent at least two cost only powers of $1+\log P$ or an additive $O(P^{1/2}(1+\log P)^2)$. As $\log P=O(T)$ all these estimates imply (5). This proof uses no asymptotic formula for primes in the short intervals.

## 3. Missing a whole block

Partition the middle range into at most $O(T^5)$ intervals of the form used in (5), cropping the last one. At the left endpoint $P=2^v$ choose $n=\lfloor(j-1)/v\rfloor$. Use the $H$ positive exponents $r=n-H,\ldots,n-1$, all at most $3T$. Each $2^{j-1}P^{-r}$ lies between $P$ and $P^{H+1}$. For a missed prime all the fractional parts $\{2^{j-1}/p^r\}$ are below $1/2$, by [note 01](01-signatures.md).

Use the nonnegative trigonometric polynomial
$$
 B(x)=1+\tfrac12\sin(2\pi x)-\tfrac12\sin^2(2\pi x).
$$
It is at least one on that half interval, has mean $3/4$, degree two and sum of absolute Fourier coefficients at most two. Majorize the miss indicator by the product of these $H$ functions. Every nonconstant Fourier term has a phase satisfying (4), since the first nonzero frequency has magnitude one or two. Partial summation in (5) bounds the total harmonic error by $O(T^5 2^H\exp(-t^5))$. By (3) the constant contribution is $O(t(3/4)^H)$, which is $O(t^{-39})$. This proves (1).

For (2) partition the specified range in the same way. The single exponent is one. The lower frequency bound gives $|z|/P\ge2^{W-2}\ge P^{4\kappa}$. For the upper bound, $\log_2 P\ge T/(4H)$ gives $|z|/P\le P^{9H}$. Summing the partially weighted (5) over the cells proves (2).

These are average estimates over varying prime divisors. They supply no digit for an individual hidden prime. The next step uses them to bound failures for uniformly sampled integers without postulating independent prime factors.
