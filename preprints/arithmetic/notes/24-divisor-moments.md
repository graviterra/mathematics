# Recovering all primes from the low bits of divisor moments

## What this solves

Let $N\ge3$ be odd and let $b$ be its bit length. Define $\sigma_k(N)=\sum_{d\mid N}d^k$, with $\sigma_0(N)=\tau(N)$ the divisor count. All the divisors in this note are positive.

**Reconstruction theorem.** A deterministic polynomial-time decoder recovers the complete prime factorization from $N$ and the residues
$$
                   \sigma_{2j}(N)\bmod 2^P,\qquad 0\le j<M,
$$
where **both $P$ and $M$ are $O(b)$**. The parameters below are computed from $N$ alone. Powers of two in a general input can first be removed by division. The residue data, if supplied, are sufficient for every dyadic binomial decision by [note 01](01-signatures.md).

Equivalently the decoder can use a single truncated polynomial
$$
 \mathcal J_N(V)=\sum_{xy=N}(1+V)^x
        \pmod{2^P,V^{2M-1}}, \qquad x,y>0 .
$$
Both orders here are linear in the bit length. Each input bit of $x$ contributes an independent multiplicative weight $(1+V)^{2^j}$ when it is set. No divisor prefix has to be guessed or queried adaptively.

The remaining computation is to obtain this polynomial from $N$ alone. The proof does not give a polynomial-time algorithm for that step. [Note 26](26-contraction.md) relates it to multiplication networks. The result here is an arithmetic reconstruction, with a direct proof and finite precision bounds. No historical priority is asserted.

## 1. The idea

A divisor is obtained by choosing one exponent independently at each prime. Divisor power sums multiply over those choices. A logarithm turns that product into a sum. In its even Taylor coefficients the intermediate prime powers disappear, leaving a contribution from each end of the range of exponents.

The logarithm used here is 2-adic. This lets us recover the information from **low** bits, the only bits available to the computation. After a second change of coordinates we obtain the exact rational function
$$
 \boxed{\displaystyle
 F(T)=\prod_{p^e\parallel N}
   \frac{(1-p^{2(e+1)}T)(1-p^{-2(e+1)}T)}
        {(1-p^2T)(1-p^{-2}T)} .} \tag{1}
$$
Its poles greater than one are exactly the squares of the primes of $N$. There is no numerical approximation to a pole. The reconstruction evaluates the function at small integer arguments exactly, then uses rational polynomial interpolation.

Earlier work includes [Bach, Miller and Shallit on factoring from divisor sums](https://www.cs.cmu.edu/~glmiller/Publications/Papers/SumsofDivisorsPerfectNumbersandFactoring.pdf), including randomized recovery, and [Shunia's preprint on deterministic recovery from divisor sums of consecutive powers of the input](https://arxiv.org/abs/2611.34242). Here the integer being factored stays fixed, and the **exponent on each divisor** varies. Only residues of those sums are required. We use neither a hypothesis on primes nor a statistical model of the factors.

## 2. Working precisions

Let $r$ be the largest integer with $(r+1)!\le N$. It bounds the number of distinct primes, since the $j$th smallest distinct integer greater than one is at least $j+1$. Use
$$
 \begin{aligned}
 B_0&=N^8(16r+5)^{2r},\\
 R&=2\operatorname{bitlength}(B_0)+2,\\
 M&=R/2+\operatorname{bitlength}(R)+2,\qquad
 W=R+M,\qquad P=W+b .
 \end{aligned} \tag{2}
$$
These constants are conservative. The product of the largest half of $1,\ldots,r$ shows $r\log(r+1)=O(b)$, hence all four precision parameters are $O(b)$.

We use $\nu$ for the exponent of 2 in a rational number and $\nu(0)=+\infty$. A statement modulo $2^w$ means a difference of valuation at least $w$. Odd denominators are inverted modulo $2^w$. All series below can be truncated to polynomial length. The logarithm of $1+z$ and the exponential of $z$ at $\nu(z)\ge2$ are given by their ordinary formal series. The bounds $\nu(m!)\le m-1$ and $\nu(m)\le\log_2 m$ show convergence and validity of substitution. The formal product, inverse and composition laws follow by the usual power series identities over the rationals.

## 3. Recovering the logarithm of the normalized sums

Write $u_p=p^2$, $l_p=\log u_p$ and $s_p=e+1$ for $p^e\parallel N$. These quantities are used to prove the formula. The decoder does not know them. Odd squares are 1 modulo 8, so $\nu(l_p)\ge3$.

Define
$$
 \phi(Z)=\log\left(\frac{\exp Z-1}{Z}\right)
     =\frac Z2+\sum_{\substack{m\ge2\\m\ \mathrm{even}}}
                  \frac{B_m}{m\,m!} Z^m .
$$
Here $B_m$ are the Bernoulli numbers defined by $Z/(\exp Z-1)$ with $B_1=-1/2$. Differentiating the logarithm gives the stated series. Odd Bernoulli numbers beyond $B_1$ vanish since $Z/(\exp Z-1)+Z/2$ is even.

For every positive even $m$, $2B_m$ is an odd 2-adic unit. One short proof uses $\sum_{i=0}^m\binom{m+1}{i}B_i=0$. Multiply by 2 and use induction. The terms $2B_0,2B_1$ contribute $2-(m+1)$. The sum of the even binomial coefficients with $2\le i\le m-2$ is $2^m-1-(m+1)$, which is even. The coefficient of $2B_m$ is odd. This proves the claim and gives a recurrence using only odd divisions.

For integer $j\ge0$ the normalized sum is
$$
 C(j)=\frac{\sigma_{2j}(N)}{\tau(N)}
   =\prod_{p^e\parallel N}\frac{1+u_p^j+\cdots+u_p^{ej}}{s_p}.
$$
Each factor is $(\exp(s_pj l_p)-1)/(s_pj l_p)$ divided by $(\exp(j l_p)-1)/(j l_p)$, interpreting a zero argument by continuity. Both series are 1 modulo 4. Thus $C(j)$ is 1 modulo 4 and
$$
 L(X)=\sum_{p^e\parallel N}\big(\phi(s_p l_pX)-\phi(l_pX)\big)
       =\sum_{m\ge1} c_m X^m,\qquad L(j)=\log C(j).
$$
In particular, for even $m\ge2$,
$$
 c_m=\frac{B_m}{m\,m!}
          \sum_{p^e\parallel N}\big((s_p l_p)^m-l_p^m\big),\qquad
 \nu(c_m)\ge 2m-\nu(m). \tag{3}
$$
Indeed each power contributes valuation at least $3m$, while the prefactor loses $1+\nu(m)+\nu(m!)$. Also $\nu(c_1)\ge2$, and all other odd coefficients vanish.

The divisor count is known exactly since $\tau(N)\le N<2^b$. To divide by it, first remove $\nu(\tau)$ powers of two from both numerator and denominator, then invert its odd part. The input precision $P$ leaves at least $W$ bits. Compute $L(j)$ modulo $2^W$ for $0\le j<M$. One implementation uses
$$
             \log u\equiv \frac{u^{2^W}-1}{2^W}\pmod{2^W}
                 \quad(u\equiv1\bmod4).
$$
Choose any ordinary representative of $u\bmod 2^W$ and square $W$ times modulo $2^{2W}$. The formula follows by expanding $\exp(2^W\log u)$. Changing the representative does not affect the logarithm at the requested precision.

## 4. Interpolation without an unaccounted division

Compute the unique degree-below-$M$ interpolation at $0,\ldots,M-1$ using the given logarithm residues. Its coefficients modulo $2^R$ are precisely $c_0,\ldots,c_{M-1}$, with $c_0=0$.

Two separate precision issues matter here.

* **Input rounding.** In the Newton basis $1,X,X(X-1),\ldots$, the coefficient at order $i$ is the $i$th forward difference at zero divided by $i!$. The difference loses no bits. The division loses at most $M-1$ bits. The change to ordinary powers has integer entries. Thus precision $W$ suffices.
* **Higher terms.** For all $m\ge M$ the bound in (3) is at least $R$, using $2m-\log_2 m$ and (2). The interpolation polynomial of $X^m$ is its remainder on division by the monic integer polynomial $\prod_{i=0}^{M-1}(X-i)$. Those coefficients are integers. The whole tail therefore contributes zero modulo $2^R$ **after** interpolation. This remainder argument avoids subtracting a second factorial loss from the tail estimate.

## 5. Recovering the endpoint powers

For $1\le k<R$ form
$$
       A_k=\sum_{\substack{2\le m<M\\m\ \mathrm{even}}}
                   \frac{4m}{2B_m}c_m k^m\pmod{2^R}.
$$
Every multiplier is integral at 2. Substituting (3) and adding the positive and negative exponential series gives
$$
 A_k\equiv\sum_{p^e\parallel N}
       \left(u_p^{s_p k}+u_p^{-s_p k}-u_p^k-u_p^{-k}\right)\pmod{2^R}.
$$
The constant terms cancel, the odd terms vanish, and the omitted terms have valuation at least $R$. This is the step which removes every interior exponent.

For each $T=4,8,\ldots,4(4r+1)$ evaluate
$$
       h_T=-\sum_{k=1}^{R-1}\frac{A_k T^k}{k},\qquad
       Y_T=\sum_{i=0}^{R-1}\frac{h_T^i}{i!}\pmod{2^R}.
$$
The first sum is $\log F(T)$ and the second gives $F(T)$ at this precision. In the first sum $T^k/k$ has valuation at least $2k-\nu(k)$. In the second, $\nu(h_T)\ge2$ and $\nu(h_T^i/i!)\ge i+1$ for $i>0$. Both tails vanish. For implementation factor out the powers of two in the denominators against the explicit powers of 4. In the exponential, replacing $h_T$ by any lift modulo $2^R$ leaves each term unchanged modulo $2^R$ by the difference-of-powers identity.

## 6. Recovering exact rational values and primes

For $v=p^{2(e+1)}$, $u=p^2$, the local factor of (1) equals
$$
             \frac{(1-vT)(v-T)}{(v/u)(1-uT)(u-T)} .
$$
The denominator is odd for the chosen arguments. Before cancellation the absolute numerator is bounded by $\prod v^2(1+T)^2$, with one factor $(1+T)^2$ per prime. We have $\prod v=N^2\operatorname{rad}(N)^2\le N^4$. The denominator bound uses $\prod vu\le N^6$. Thus numerator and denominator are at most $B_0$ in absolute value. There are no poles at the chosen arguments.

Since $2^R>2B_0^2$, a residue specifies at most one reduced rational with those bounds and positive odd denominator. Two such fractions would have cross difference divisible by $2^R$ and of smaller magnitude. Write $H=2^{R/2}$, so $B_0<H/2$. Run the extended Euclidean algorithm on $H^2$ and $Y_T$. Consider the first remainder $w=sH^2+tY_T$ below $H$. The previous remainder times $|t|$ is at most $H^2$ by the determinant identity for consecutive remainders, hence $0<|t|\le H$. For the true reduced fraction $a/c$, the integer $cw-at$ is divisible by $H^2$ and has magnitude at most $B_0(w+|t|)<H^2$. Therefore $cw=at$.

In fact $|t|=c$. Coprimality of $a,c$ gives $c\mid t$. In the other direction $cs=t(a-cY_T)/H^2$ is a multiple of $t$ since $a-cY_T$ is divisible by $H^2$. The Euclidean row is primitive, so $\gcd(s,t)=1$ and $t\mid c$. Thus $w=|a|<H/2$. This proves that stopping at the first remainder below $H/2$, as in the experiments, selects the same row. Return $w/t$ and verify the resulting fraction directly against the residue.

Both polynomial degrees in (1) are at most $2r$. Solve the rational linear equations $U(T)=Y_T^{\mathrm{exact}} Z(T)$ at the $4r+1$ points for a nonzero pair of polynomials of degrees at most $2r$. The known existence of (1) guarantees a solution. The cross product with the true pair has degree at most $4r$ and vanishes on all the points, hence vanishes identically. Cancel the polynomial gcd. No numerator root can coincide with a denominator root since $p^{e+1}$ cannot equal any prime.

The roots of the reduced denominator greater than one are exactly the distinct integer squares $p^2$. They may be extracted by rational polynomial factorization or just by bisection. For the latter all the roots are real and simple. At any half-integer endpoint above 1, the sign variations of the coefficients of $Z(X+\text{endpoint})$, omitting zeros, give the exact number of roots above that endpoint by Descartes' rule. Equality follows by applying the rule also to the negated variable and using real-rootedness. Bisect the integer range from 2 to $N^2$ and retain only occupied intervals. Take integer square roots and divide the original integer repeatedly to determine the exponents.

All linear algebra and polynomial operations here have polynomial bit cost. In particular, clearing the denominators of the sample equations gives a matrix of polynomial dimension and polynomial entry lengths. Minors have polynomial bit lengths by the determinant expansion, so exact elimination is sufficient.

## 7. One weighted multiplication count suffices

The operator $\mathcal D=(1+V)\,d/dV$ satisfies $\mathcal D(1+V)^x=x(1+V)^x$. Consequently
$$
           \sigma_{2j}(N)=(\mathcal D^{2j}\mathcal J_N)(0)\pmod{2^P}.
$$
Each differentiation loses one degree of precision. The maximum order $2M-2$ is available from the retained $2M-1$ coefficients. There is no division by a factorial in this conversion. In the other direction the prime factorization gives the moment list by geometric sums. One can compute a truncated binomial coefficient moment via the falling-factorial basis using sufficiently many extra bits for its factorial denominator, or obtain the ordinary moments directly from the Euler factors. Thus the moment list and factorization have deterministic polynomial-time reductions in both directions.

## 8. Example and verification

For $N=45$, (2) gives $r=3$, $R=160$, $M=90$ and $P=256$. The recovered function is
$$
 \frac{(T-729)(729T-1)(T-625)(625T-1)}
 {2025(T-9)(9T-1)(T-25)(25T-1)} .
$$
Its values at 4 and 8 are $600967/135$ and $762777169049/28611225$. The two integer poles give 3 and 5 after taking square roots. Repeated division gives $45=3^2\cdot5$. In this example 66 of the 90 input moments exceed the supplied residue range.

[The per-input record](divisor-moments.csv) covers 269 odd inputs. Reconstruction matched all prime factors and exponents, all 4,369 rational samples and all tested endpoint power sums. Of 32,361 input moments, 26,202 were large enough to lose high bits. A separate test starting at the truncated polynomial covered all 255 odd inputs from 3 through 511 and matched all 9,471 dyadic coefficient decisions. The controls used enumerated divisors and, for small cases, explicit binomials. See [the replay guide](REPLAY.md). None of the controls shows an efficient way to compute the initial polynomial.
