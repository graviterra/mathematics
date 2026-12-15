# Two intervals and a polynomial certificate for missing factors

Research note • 14 December 2026

**Result.** Take an odd semiprime $N=pq$ with both primes at least $c_0\sqrt N$ for some fixed $c_0>0$. Their values are hidden. Put $b=\operatorname{bitlength}(N)$, $B=2^b$, $A=2^i$ with $1\le i<b$. We can decide $N\mid C_i C_b$ in deterministic polynomial time in $b$ whenever

$$
 \min\{|B-N-A|,\ |2N-B-A|\}\ \le\ b^K N^{1/4}
$$

for any fixed $K\ge0$. Neither binomial is expanded. This is a **promise theorem**. A small error alone does not certify the size of the factors. The same proof gives a width of $b^K N^{\beta^2}$ for a lower bound $c_0N^\beta$ on each of the two primes, for fixed rational $0<\beta\le1/2$. Integer square root handles a square of a prime.

The interval is where a *missing* contribution forces a multiple. A polynomial searches that interval for exceptional multiples. It need not find a divisor on a yes instance. The exponent comes from the classical univariate approximate common divisor method, not a new lattice bound. The application to the decision problem and the extension to several prime factors below are derivations in this project.

## 1. Two choices of endpoint

Use either row of this table. In both rows let $\delta=E-A$, $X=|\delta|$, $R=B/A$.

| Case | $E$ | Relation | $z$ for a hit $T=A+x$ |
|---|---|---|---|
| Difference | $B-N$ | $N=B-A-\delta$ | $\delta-x$ |
| Reflected | $2N-B$ | $2N=B+A+\delta$ | $x-\delta$ |

Both endpoints $A,E$ are strictly between 0 and $N$ and coprime to $N$. For every $D=p^h>1$ dividing $N$,

$$
 \lfloor B/D\rfloor\bmod 2
 =1-(\lfloor E/D\rfloor\bmod 2).
$$

In the first row $N/D$ is odd. In the second row $2N/D$ is even and one must round $E/D$ up when subtracting. Its fractional part is nonzero. These are two different reasons for the same complement.

By the [local valuation formula](01-signatures.md), if a prime $p$ is deficient, some $1\le h\le\nu_p(N)$ has both quotient parities zero at $A,B$. Otherwise the first $\nu_p(N)$ levels alone suffice. At this level the parity is even at $A$ and odd at $E$. Moving from the smaller endpoint to the larger must cross a multiple of $D$. Take the first such multiple $T$. Therefore

$$
 D\mid A+x,\quad 0<|x|<X,\quad x\delta>0,\qquad
 x\text{ odd for }\delta>0,\quad x\text{ even for }\delta<0.
$$

The parity follows from that of the next quotient and the oddness of $D$. In particular $p\mid\gcd(N,A+x)$. We also have $A\equiv-x$ and $B\equiv z$ modulo the entire gcd. These congruences will be useful in [the elimination note](09-elimination.md).

A hit only identifies a candidate. Levels above the required exponent may still contribute. If no suitable hit exists the answer is yes. For instance in the reflected case $\delta=-2$ there is no eligible interior even offset. This proves a yes result for all odd $N$ in that family, including repeated prime factors.

## 2. A checkable polynomial

Suppose $W$ is a lower bound for the prime being sought. Let $a$ be a centre and $Y\ge1$ an integer radius. At first take $a=A$, $Y=X$. Find a nonzero integer polynomial $H(Z)=\sum_{j=0}^{n-1}h_jZ^j$ and a positive integer $m<n$ with

$$
 N^{m-k}\ \bigg|\ \sum_{j=k}^{n-1}\binom{j}{k}h_j(-a)^{j-k}
       \quad (0\le k<m),\qquad
 \sum_j|h_j|Y^j<W^m. \tag{1}
$$

**Why it works.** The first sum is the coefficient of $U^k$ in $H(U-a)$. If $d\ge W$ divides $N$ and $a+y$, every term of $H(y)$ is divisible by $d^m$. This uses $N^{m-k}$ for the first $m$ terms and $(a+y)^k$ for all others. For $|y|\le Y$ the norm condition makes $|H(y)|<d^m$. Thus $H(y)=0$ **as an integer**.

Compute all integer roots of this low degree polynomial using [polynomial factorization over the rationals](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf). Retain only offsets satisfying the interval and parity conditions. Compute a gcd for each. A nontrivial gcd is proper because $0<A+x<N$. For distinct semiprimes one such hit gives both factors. Evaluate the full local valuations, including the higher levels. With no hit return yes under the stated lower bound. The polynomial may have extra roots.

## 3. Constructing the certificate in polynomial time

This is the linear univariate case of [Howgrave-Graham's approximate common divisor method](https://dblp.org/rec/conf/calc/Howgrave-Graham01.html). See also [Cohn and Heninger](https://arxiv.org/abs/1108.2714). No independence assumption about several multivariate polynomials enters this argument.

For $0\le k<n$, put $\ell=\min(k,m)$ and use the rows given by the coefficient vectors of

$$
       N^{m-\ell}(a+Z)^\ell Z^{k-\ell}
$$

with column $j$ scaled by $Y^j$. Integer combinations satisfy the divisibility conditions in (1). The matrix is triangular with determinant

$$
           N^{m(m+1)/2}Y^{n(n-1)/2}.
$$

[LLL reduction](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf) with parameter $3/4$ gives a nonzero vector whose 1-norm is at most

$$
 \sqrt n\,2^{(n-1)/4}N^{m(m+1)/(2n)}Y^{(n-1)/2}.
$$

Undo the column scaling to obtain integer coefficients. Here is a bit bound including the endpoint exponent. Take $W\ge cN^\beta$ for a fixed $0<c\le1$, $n=b$, $m=\lfloor n\beta\rfloor$. Handle the bounded initial values with $m=0$ or $m=n$ separately. Let $Y=\lfloor 2^{-L}N^{\beta^2}\rfloor$ for a sufficiently large fixed integer $L$. The base-two logarithm of the norm bound divided by $W^m$ is at most

$$
 \tfrac12\log_2 n+\tfrac{n-1}{4}
 +\left(\frac{(m-n\beta)^2}{2n}+\frac{m}{2n}-\frac{\beta^2}{2}\right)\log_2 N
 -\tfrac{L(n-1)}{2}+m\log_2(1/c).
$$

The parenthesis is at most $1$ for $n\ge2$. For example $L\ge 8+4\lceil\log_2(1/c)\rceil$ suffices for all sufficiently large $b$. This proves (1). A promised lower bound $c_0 N^\beta$ can be rounded down with a fixed smaller constant $c$. All rational powers can be bounded with integer roots. The finite initial range where these choices fail can be covered by trial division.

Cover the desired offset interval by $O(1+X/Y)$ translated intervals of radius $Y$. For centre shift $s$ use $a=A+s$ and translate each root back via $x=s+y$. This takes polynomially many blocks for $X\le b^K N^{\beta^2}$. Each lattice has dimension $O(b)$ and entries of $O(b^2)$ bits. Reduction and univariate factorization are polynomial in these parameters. The explicit test (1) also allows small fixed dimensions on individual instances.

## 4. Several prime factors, including repetitions

The same argument works for odd $N$ whose **every prime divisor** is at least $c_0N^\beta$ for fixed rational

$$
            2-\sqrt3 < \beta \le 1/2
$$

and the same width $X\le b^K N^{\beta^2}$. In particular it covers products of three comparable primes with width $b^K N^{1/9}$. It is enough to show that each eligible nontrivial gcd contains only one distinct prime.

Let $g=\gcd(N,A+x)$. Then $g\le A+X$ and $g\mid Rx+z$. For the difference endpoint, $Rx+z$ cannot vanish since $x,\delta-x$ have the same sign. For the reflected endpoint a zero would imply $\delta=(R+1)x$ and $2N=(R+1)(A+x)$. Then $R+1$ is an odd divisor of $N$ with $1<R+1\le X$. This contradicts the prime lower bound for sufficiently large $N$ since $\beta^2<\beta$. With $Rx+z\ne0$, its absolute value is at most $RX$ since $|x|+|z|=X$. Consequently

$$
 g\le\min(A+X,BX/A)\ \le\sqrt{BX}+X .
$$

The right hand side is $O(b^K N^{(1+\beta^2)/2})$. The condition $\beta>2-\sqrt3$ gives $(1+\beta^2)/2<2\beta$. Thus $g<W^2$ for large enough $N$, where $W$ is the rounded lower bound. Two distinct prime divisors would violate this inequality. In fact $g$ must be prime if it is greater than one. Check $\nu_g(N)$ in the original input and compare the two full valuations. Process all hits. Reject on any deficiency and accept otherwise.

The proof permits a bounded initial range handled separately. A simpler implementation checks the numerical bound and possible zero relation before invoking this version. The argument does not say that a typical integer satisfies the prime-size promise. Removing small prime factors changes the normalized size, and changing $N$ also changes the endpoints. These steps cannot silently preserve the hypotheses.

## 5. What the computations establish

* [Sixteen deliberately structured examples](lattice-certificates.csv) range from 96 to 257 bits. The seven-dimensional search found a short polynomial in each. In six cases there was no root in the interval, in six a factor was found and the answer was yes, and in four a factor was found and the answer was no. The interval width in the 256-bit no-hit example was $829\,301\,914\,287$.
* In hindsight every one of those polynomials was the cube of a quadratic up to sign. This matters because those examples alone could exaggerate the importance of lattice reduction. The [three controls](lattice-controls.csv) use a ninth-dimensional search. Their polynomials have no root even modulo the indicated small integer. The elementary quadratic size bound from the next note exceeds the smaller prime there.
* The checks of (1), root lists, [primality witnesses](primality-certificates.csv) and valuation totals use integer arithmetic independent of the lattice search. See the [replay guide](REPLAY.md). The factors in the tables validate the promise and the answer. The search uses $N,A,X,W,m,n$ alone. No test asserts the large instances are difficult to factor by other means.

For a general pair, even the smaller of the two intervals may be of order $N$. The number of blocks can then be exponential. The available certificate gives no basis for skipping the uncovered blocks or ignoring primes below $W$.
