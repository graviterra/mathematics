# One fixed binomial question against polynomial phases

## What is being tested?

We can ask a single question about the original coefficients, at indices determined solely by the bit length. How much useful prediction can a function of the form $\exp(2\pi i P(N))$ provide, where $P$ is any real polynomial of fixed degree? A linear phase includes every ordinary Fourier frequency with any modulus. A quadratic phase includes frequencies of $N^2$ at arbitrarily high precision.

For the semiprime population specified below every such correlation with the centered answer is exponentially small in the input length. The result is uniform in **all coefficients** of the polynomial. [Note 32](32-bit-complexity.md) derives implications for bit queries and bounded-depth circuits. These are restricted lower bounds. They leave open the stated goal of a general classical polynomial-time algorithm.

## 1. Statement

Write $e(t)=\exp(2\pi i t)$ and put
$$
 S=2^{b/2},\quad I=[3S/4,S),\quad
 i=\lfloor13b/18\rfloor,\quad j=i\ \text{or}\ i+1.
$$
Use the uniform distribution on unordered pairs of distinct primes $p,q\in I$, setting $N=pq$. Equivalently sample ordered distinct pairs and ignore order. All products have bit length $b$. Write
$$
       Y(N)=[N\mid C_i C_j],\qquad
       a=\begin{cases}1/2&j=i,\\3/4&j=i+1.\end{cases}
$$

**Theorem.** For every fixed integer $d\ge1$, uniformly in real polynomials $P$ of degree at most $d$,
$$
 \boxed{\displaystyle
  \left|\mathbb E[(Y-a^2)e(P(N))]\right|
    \ll_d (1+b)^{O_d(1)}\,2^{-b/(18\cdot 2^{d-1})}.}             \tag{1}
$$
The constant polynomial handles the mean. In particular the answer tends to yes with probability $1/4$ for the repeated index and $9/16$ for the adjacent indices. A useful lower bound must account for this asymmetry. Subtracting the actual mean instead of $a^2$ costs at most a factor of two in (1).

The proof uses [the prime number theorem](https://dlmf.nist.gov/27.2), [Vaughan's identity and Type I and II sums in Montgomery and Vaughan, chapter 17](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf), and the [second derivative test, Theorem 2.2 in Graham and Kolesnik](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf). We supply the decomposition, estimates, transfer to a discontinuous digit, and the argument for arbitrary fixed degree. No conjecture about primes in short intervals or independent digits is used.

## 2. Reduction to a single prime

For all sufficiently large $b$, $2^j<p^2$ throughout $I$. The prime valuation from [note 01](01-signatures.md) therefore has just one possible term. Define $A(p)$ to be the indicator of divisibility of the product by $p$. With $T=2^{i-1}$,
$$
 A(p)=\begin{cases}
 [\{T/p\}\in[1/2,1))& j=i,\\
 [\{T/p\}\in[1/4,1))& j=i+1 .
 \end{cases}                                                    \tag{2}
$$
Here $\{x\}$ denotes fractional part. The first two binary digits of $\{T/p\}$ are the two successive quotient parities. The product requires at least one of them locally for the adjacent case, and a single one for the repeated case. Both intervals have length $a$ as defined above. Also $T\asymp S^{13/9}$.

It suffices to show that for every polynomial $Q$ of degree at most $d$,
$$
 \left|\sum_{p\in I,\ p\ {\rm prime}}(A(p)-a)e(Q(p))\right|
 \ll_d S^{1-\gamma}(\log S)^{O_d(1)},\qquad
             \gamma=\frac{1}{9\cdot 2^{d-1}}.                    \tag{3}
$$
Indeed $Y=A(p)A(q)$, and
$$
 Y-a^2=(A(p)-a)A(q)+a(A(q)-a).
$$
In each summand fix the other prime and apply (3) to $Q(t)=P(tq)$ or $P(pt)$. Excluding the diagonal costs at most one per fixed prime. The prime number theorem gives $\asymp S/\log S$ choices in $I$. This proves (1) once (3) is established.

## 3. An interval estimate uniform in a polynomial twist

Let $\mathcal I$ be any subinterval of $[M,2M]$, $M\ge2$, $z\ne0$, $F=|z|/M$, and $\theta=2^{-(d-1)}$. Then
$$
 \frac1M\left|\sum_{n\in\mathcal I} e(z/n+Q(n))\right|
 \ll_d \left(\frac1M+\frac{\sqrt F}{M}+\frac1{\sqrt F}\right)^\theta.
 \tag{4}
$$
The estimate remains valid with fixed constant changes of endpoints. All sums over intervals here are over integers unless primes are specified.

For $d=1$ the second derivative of $z/t+Q(t)$ has magnitude comparable to $F/M^2$, proving (4) by the second derivative test. For $d>1$ take $s=d-1$ successive positive differences, with shifts $1\le h_r\le H=\lfloor M/(4s)\rfloor$. Bounded $M$ can be absorbed into the constant. The repeated differencing inequality bounds the $2^s$ power of the left side by a constant depending on $s$ times
$$
 H^{-1}+H^{-s}\sum_{h_1,\ldots,h_s}
 \frac1M\left|\sum_{n\in\mathcal I_{\bf h}}
     e(\Delta_{h_1}\cdots\Delta_{h_s}(z/n+Q(n)))\right|.
$$
Here $\Delta_h f(n)=f(n+h)-f(n)$, and the interval retains all shifted arguments in $\mathcal I$. For clarity, one step follows by writing $H$ copies of the sum with shifted zero-extended summands, applying Cauchy–Schwarz over at most $M+H+2$ positions and separating the diagonal. The resulting bound for the normalized square is $O(1/H+H^{-1}\sum_h|\sum e(\Delta_h f)|/M)$. Squaring and applying Cauchy–Schwarz to the average gives the displayed iteration.

The polynomial is now linear or constant. Repeated integration of the $(s+2)$nd derivative of $z/t$ over the shift box shows the second derivative of the remaining phase has constant sign and magnitude comparable, with constants depending only on $s$, to
$$
         \frac F{M^2}\prod_{r=1}^s\frac{h_r}{M}.
$$
The shifted arguments are all at scale $M$. The second derivative test thus bounds the inner normalized sum by a constant times
$$
 \frac{\sqrt F}M+\frac1{\sqrt F}\prod_r (M/h_r)^{1/2}.
$$
The average of the product is bounded in terms of $s$, using $\sum_{h\le H}h^{-1/2}\le2\sqrt H$. Taking the $2^s$th root proves (4).

## 4. Prime sums at the required frequencies

Set $K=\lfloor S^{1/9}\rfloor$. For $1\le |h|\le K$ put $F=|h|T/S$. The range
$$
                 S^{4/9}\ll F\ll S^{5/9}                         \tag{5}
$$
explains the choice of index. We show, uniformly over every subinterval $J\subset I$, that
$$
 \left|\sum_{n\in J}\Lambda(n)e(hT/n+Q(n))\right|
 \ll_d S^{1-\theta/9}(\log S)^{O_d(1)}.                        \tag{6}
$$
Here $\Lambda$ is the von Mangoldt function. With $U=V=\lfloor S^{1/4}\rfloor$ and Dirichlet convolution denoted by $*$, write
$$
 \Lambda=\Lambda_{\le V}+\mu_{\le U}*\log
       -\mu_{\le U}*\Lambda_{\le V}*1
       +(\mu_{>U}*1)*\Lambda_{>V}.
$$
This follows by substituting $\log=1*\Lambda$ and $\mu*1$ equal to the convolution identity. The first term vanishes on $J$ for large $S$.

**Type I.** The second and third terms have outer variable $m\le UV$ and inner variable $n$ at scale $S/m$. The outer coefficients are bounded by $1$ or $\sum_{v\mid m}\Lambda(v)=\log m$. The inner weight is 1 or $\log n$, removed by partial summation. In (4) applied to $hT/(mn)+Q(mn)$ the frequency parameter is comparable to $F$. Because $S/m\ge S^{1/2}$, both $\sqrt F/(S/m)$ and $F^{-1/2}$ are $O(S^{-2/9})$. Thus the bound after summing $S/m$ over $m$ is $O_d(S^{1-2\theta/9}(\log S)^{O(1)})$.

**Type II.** Split the last term into dyadic ranges. Interchange variable names when needed so the lengths satisfy $M\ge L$, $ML\asymp S$, $M\gg S^{1/2}$, $L\gg S^{1/4}$. Write the coefficients $a_m,b_l$. In either order
$$
   \sum_{m\asymp M}|a_m|^2\ll M(\log S)^3,\qquad
   \sum_{l\asymp L}|b_l|^2\ll L(\log S)^3 .
$$
Indeed $\Lambda\le\log(2S)$ and $|\mu_{>U}*1|\le\tau$. For $\sum_{n\le x}\tau(n)^2$ count pairs of divisors $r,s$ and bound the number of common multiples by $x/\operatorname{lcm}(r,s)$. Writing $r=ga,s=gb$ with $g=\gcd(r,s)$ reduces the upper bound to $x\sum_{g,a,b\le x}1/(gab)$.

Apply Cauchy–Schwarz in the longer variable $m$ and expand the squared inner sum over $l_1,l_2$. On the diagonal the inner sum over $m$ is $O(M)$. For $t=|l_1-l_2|\ge1$, the phase is
$$
     \frac{hT(1/l_1-1/l_2)}m+Q(ml_1)-Q(ml_2).
$$
The intersection of the two product restrictions is an interval. The new parameter is comparable to $Ft/L$, so (4) bounds the sum over $m$ divided by $M$ by
$$
       O_d\left(M^{-\theta}+(\sqrt F/M)^\theta
                    +F^{-\theta/2}(L/t)^{\theta/2}\right).
$$
For each difference $t$ the sum of $|b_l b_{l+t}|$ is at most the squared 2-norm. Also $\sum_{t\le 2L}(L/t)^{\theta/2}\ll L$. Dividing the squared bilinear sum by $(ML)^2$ therefore gives at most a power of $\log S$ times
$$
  L^{-1}+M^{-\theta}+(\sqrt F/M)^\theta+F^{-\theta/2}
       \ll_d S^{-2\theta/9}.
$$
The outer square root and the logarithmic number of blocks prove (6).

The contribution of prime powers of exponent at least two is $O(S^{1/2}(\log S)^2)$ by counting their possible bases and exponents. Removing them and applying partial summation to remove the logarithm proves the same bound as (6) for the unweighted sum over primes. Uniformity in $J$ was used here.

## 5. Passing from smooth frequencies to an exact binary test

For either interval in (2) let $g$ be its indicator on the unit circle minus its length. Convolve with the Fejér kernel
$$
      K^{-1}\left|\sum_{h=0}^{K-1} e(hx)\right|^2 .
$$
It has integral one, degree $K-1$, and is bounded by $\min(K,1/(4K\|x\|^2))$, where $\|x\|$ is distance to the nearest integer. The convolution has zero constant term and coefficient sum in absolute value $O(\log(2K))$ by integration of $e(-hx)$ over the interval. At a point a distance $r$ from the nearer jump, its error is $O(\min(1,1/(Kr)))$ by integrating the kernel outside that radius. At a jump use the bound 1.

For $n\in I$, the number of **all integers** with $T/n$ within $\epsilon$ modulo 1 of a jump is
$$
                       O(S\epsilon+T/S+1).
$$
Indeed there are $O(T/S+1)$ translates and on this interval $|(T/x)'|\asymp T/S^2$. Each preimage has length $O(\epsilon S^2/T)$ and contains at most its length plus one integers. In this estimate $T/S\gg1$. Count first distances below $1/K$, then dyadic bands from $1/K$ to 1. The total absolute approximation error is
$$
                O(S\log(2K)/K+T/S+1).
$$
This bound also holds for the prime subset with an arbitrary unit-modulus twist. The nonzero Fourier terms were bounded in section 4. Since $T/S\asymp S^{4/9}$, the error fits inside (3). This completes the proof.

## 6. Why this choice of scale?

Suppose instead that $T/S\asymp S^r$ and the cutoff is $S^u$. For linear twists the Type II square root permits savings of $r/4$ and $(1-r-u)/4$ in the exponent, while smoothing saves $u$. Equating the three gives $r=4/9$, $u=1/9$. This optimizes the displayed elementary estimate for linear twists. It makes no assertion of optimality among other analytic methods. The same index works for every fixed higher degree with the loss in (1).

[The finite table](frequency-audit.csv) measures some linear and quadratic frequencies and exact residue advantages. A finite grid cannot certify a uniform bound over real coefficients. The proof above is the reason for uniformity. See [note 32](32-bit-complexity.md) for what it does and does not imply.
