# Deterministic splitting from a coarse comparison of a root sum

## 1. What has changed

For odd $N>1$ let $b$ be its bit length, $s$ its number of distinct prime factors, $e(x)=\exp(2\pi i x)$ and
$$
        T_N(a)=\sum_{\substack{0\le r<N\\r^2=1\bmod N}}e(ar/N),
             \qquad F(a)=\log |T_N(a)|.
$$
Logarithms without subscripts are natural. Call the bit $[|T_N(a)|>1]$ the loudness comparison. A sum over $2^s$ terms can be long even when its description is short.

**Theorem.** There is a deterministic classical polynomial-time reduction from factoring to this one comparison on a public list of polynomially many fractions
$$
          a=j p^{-1}\bmod N,\qquad 0\le j<p,
$$
where $p$ runs over small odd primes bounded by a polynomial in $b$. Each split uses a nonadaptive list. There is also a version with errors. Return a number $g(a)$ in $[-1,1]$, represented with polynomial bit length. It suffices that the answers equal the sign of $F(a)$ outside the following exceptions.

* All positions with $|F(a)|\le\sqrt{s}/32$ may be answered arbitrarily.
* A further fraction at most $1/1024$ of the queries, in the weighting in section 4, may be answered arbitrarily. Errors may be correlated.

The procedure knows neither $s$ nor the positions of the exceptions. A fixed gap $1/32$ in the logarithm also suffices. The guarantee is per input. The proof uses a stronger sufficient condition on a single correlation, so correct real-valued estimates of $F$ are unnecessary.

The result provides the readout if the comparison can be implemented efficiently. **The comparison itself has not been evaluated in polynomial time here.** In particular it is invalid to count the factored formula below as a public implementation. [Note 50](50-individual-frequencies.md) treats the individual frequencies of the actual bit. [Note 51](51-grid-experiments.md) describes the finite tests.

## 2. Why there is a logarithm

For the proof only write $N=\prod_i m_i$ with $m_i$ the distinct maximal prime powers and put
$$
       E_i=(N/m_i)((N/m_i)^{-1}\bmod m_i).
$$
The $E_i$ are the Chinese remainder idempotents. The roots of one correspond to all independent choices of signs on the $E_i$. Hence
$$
 T_N(a)=\prod_i 2\cos(2\pi a E_i/N),\qquad
 F(a)=\sum_i f([2aE_i]_N/N),\qquad
 f(x)=\log|1+e(x)|.
$$
The modulus is odd, so no factor vanishes. Each term of $F$ depends on only one coordinate of $a$. In the normalized Fourier expansion on $\mathbb Z/N$, every nonconstant frequency in that term is a multiple of $N/m_i$ with gcd with $N$ strictly between 1 and $N$ when $s\ge2$. This is the crucial distinction between the original sum and its logarithmic magnitude. Every frequency of $T_N$ itself is a **unit**. The nonconstant frequencies of $F$ are all **nonunits**.

An equivalent comparison is the magnitude of a Salié sum with a known square parameter. Define the Jacobi symbol $\chi$ modulo $N$ and
$$
  S_N(t,1)=\sum_{x\in(\mathbb Z/N)^\times}
                  \chi(x)e((tx+x^{-1})/N).
$$
For a unit $a$,
$$
                     |T_N(a)|=|S_N(a^2/4,1)|/\sqrt N.          \tag{1}
$$
Division inside an additive character is modular. Here is a derivation including prime powers. Transform $A(t)=\sum_{y^2=4t}e(y/N)$ in $t$ with kernel $e(-xt/N)$. This gives the sum over $y$ of $e((y-xy^2/4)/N)$. For a nonunit $x$ translate $y$ by $N/\gcd(x,N)$ to see cancellation. For a unit complete the square to obtain $e(x^{-1}/N)G(-x/4)$, where $G(v)=\sum_y e(vy^2/N)$.

For a unit multiplier $u$, $G(uv)=\chi(u)G(v)$ when $v$ is a unit. At an odd prime this follows by counting the preimages of each square. At prime powers the quadratic sum of exponent $h\ge2$ is the prime times the corresponding sum at exponent $h-2$, by summing the last digit first. The Chinese remainder theorem combines the local ratios since the extra twists cancel. Also $|G(v)|^2=N$ by changing the variables in the squared magnitude to their sum and difference. Fourier inversion now gives $A(t)=G(-1)S_N(t,1)/N$. When $4t=a^2$ the roots are exactly $ar$, proving (1). For classical context see [the prime-modulus Salié identity, section 4.1.2](https://www.franklynwang.com/pdfs/2021_Spring_Math229_report.pdf#page=9).

## 3. Uniform bounds without knowing the factors

First handle primes and perfect powers by primality testing and integer roots, and strip small prime factors. At each remaining split we can assume $s\ge2$ and all $m_i>4096b$. Section 4 also specifies trial division up to the largest auxiliary prime.

For a function $H=\sum_k c_k e(ka/N)$ write $\|H\|_A=\sum_k|c_k|$. This norm bounds the supremum and is submultiplicative. We need
$$
 \|F\|_A\le R=4b,\qquad
 0\le \mu=\mathbb E F\le1/4096,\qquad
 .77s\le\mathbb E F^2\le .9s,\qquad
 \mathbb E F^4\le9.5s^2.                                     \tag{2}
$$
The expectation is over uniform $a\bmod N$.

**Fourier norm.** For a single odd $m$, use
$$
     f(x)=\sum_{h=1}^{\infty}(-1)^{h-1}\cos(2\pi hx)/h
                \qquad(x\ne1/2\bmod1).
$$
This follows by taking the real part of the series for $\log(1+z)$ from inside the disk, with convergence on the stated boundary by partial summation. At $x=j/m$ one has $|1+e(x)|\ge2/m$. The partial sums of the geometric tail have magnitude at most $2/|1+e(x)|\le m$. Thus truncation at $m^2$ has pointwise error at most $1/m$. The retained series has Fourier norm at most $1+2\log m$ and the error has norm at most 1 by bounding each of the $m$ Fourier coefficients. Pulling the function back to the full group through its coordinate preserves the norm. Summing gives $\sum_i(2+2\log m_i)\le4b$.

**Single-coordinate moments.** The product of $|1+e(j/m)|$ over all $j$ equals 2 by evaluation of $X^m-1$ at $-1$. Thus the mean is $\log(2)/m$. The continuous second moment is $\frac12\sum_{h\ge1}h^{-2}=\pi^2/12$ by orthogonality. The series converges in mean square by square summability, and its pointwise limit identifies that limit almost everywhere. The negative tail of $f$ has measure $2\arcsin(e^{-t}/2)/\pi\le e^{-t}/3$ for $t\ge0$, by convexity on $[0,1/2]$. For the discrete second moment truncate below $-L$, $L=\log(m/2)$. This changes no grid value. The variation of the resulting square is at most $2L^2+1$. The error of the equal grid average from the integral is at most this variation divided by $m$, by summing the oscillations on the grid cells. The missing integral of the square is at most $4(L+1)/(3m)$ by the negative tail bound. The total error is below $.04$ for $m\ge4096$.

For the fourth moment, at distance $x\in(0,1/2]$ from the singularity the fourth power of the negative part is $\max(0,-\log(2\sin(\pi x)))^4$. It is convex, since the inner negative logarithm is convex and the positive-part fourth power is convex and nondecreasing. For odd $m$ the distances are the midpoints $(j+1/2)/m$ in each half, with the remaining point at distance $1/2$ contributing zero. Midpoint sums for this function are bounded above by its integral. The tail integral gives at most $4!/3=8$, and the positive part contributes at most $(\log2)^4<1$.

**Combining coordinates.** The variables are independent under the Chinese remainder theorem. Each centered variance is between $.77$ and $.87$. Each centered fourth moment is at most $(9^{1/4}+1/4096)^4<9.1$ by the norm triangle inequality. In the sum of centered variables only individual fourth moments and paired squares survive, giving a bound $9.1s+3(.87)^2s(s-1)\le9.1s^2$. Adding the mean of size at most $1/4096$ gives (2). The estimates require no asymptotic distribution theorem.

## 4. A deterministic replacement for uniform sampling

Take all odd primes $p\le X$ for a bound chosen shortly. Set $w_p=\lfloor\log_2p\rfloor$, $W=\sum_p w_p$. Let $\mathcal D$ be the public multiset of fractions in section 1, assigning mass $w_p/(Wp)$ to a pair $(p,j)$. If necessary the same point can occur several times. The algorithm may use even different answers on repeated points. Trial division up to $X$ can be done first. All fractions with $j\ne0$ are then units. At $j=0$ use the answer $+1$ since $T_N(0)=2^s$.

Here is the estimate for the bias of the sample. Fix $0<k<N$. At prime $p$ let $0\le t<p$ solve $k+tN=0\bmod p$. On the grid,
$$
    e(ka/N)=e((t+k/N)j/p).
$$
Put $h=\min(t,p-t)$. By the geometric sum formula the average over $j$ has magnitude at most 1 for $h\le1$ and at most $1/(2(h-1))$ for $h\ge2$, using the distance of $t+k/N$ from a multiple of $p$. For each possible $h$, every such $p$ divides $k+hN$ or $k-hN$, both nonzero. Consequently the total weight at that $h$ is at most $2(b+\lceil\log_2(X+1)\rceil)$. With $B_X=\lceil\log_2(X+1)\rceil$ the bias of any nonconstant character is bounded by
$$
      \epsilon_X=\frac{2(b+B_X)(3+B_X)}{W}.                  \tag{3}
$$
The harmonic sum bound here uses $1+\log X\le1+B_X$. This argument works for all frequencies at once, without knowing a prime factor of $N$.

Double $X$ from 8 until $\epsilon_X\le1/(128R^4)$ and the interpolation bound in section 6 holds. The procedure has polynomial cost. Indeed the elementary central binomial estimate in [note 47](47-digit-complexity.md) gives $\pi(X)\gg X/\log X$ for these dyadic bounds, so $W$ grows at least that fast. If a small factor is found first, recurse on the smaller inputs.

For each $j=1,2,3,4$, the discrepancy between the two averages of $F^j$ is at most $\epsilon_X R^j$. In particular
$$
    \tfrac34s\le \mathbb E_{\mathcal D} F^2\le s,\qquad
    \mathbb E_{\mathcal D}F^4\le10s^2.
$$
Hölder's inequality gives
$$
   \mathbb E_{\mathcal D}|F|
       \ge \frac{(\mathbb E_{\mathcal D} F^2)^{3/2}}
                {(\mathbb E_{\mathcal D} F^4)^{1/2}}
       \ge\frac15\sqrt{s}.                                  \tag{4}
$$
This only uses a small Fourier norm of $F$, never of its discontinuous sign.

## 5. From one bit to lists modulo the small primes

The allowed near-zero errors cost at most $2\sqrt{s}/32$ in (4). The exceptional mass $1/1024$ costs at most $2\sqrt{s/1024}$ by Cauchy–Schwarz. Thus
$$
             \mathbb E_{\mathcal D}g F\ge(1/5-1/8)\sqrt{s}
                              \ge\sqrt{s}/16.                \tag{5}
$$
Any source of bounded signed answers satisfying just the last inequality will do, even if it does not predict loudness in the stated sense.

Remove the constant term of $F$, costing at most $1/4096$ in (5). The Fourier norm bound now forces some single $0<k<N$ with
$$
      1<\gcd(k,N)<N,\qquad
      |\mathbb E_{\mathcal D}g(a)e(ka/N)|\ge\delta=1/(32R).   \tag{6}
$$
The coefficient being measured here belongs to the public sample of the **answers**, and need not be a Fourier coefficient of $g$ on the full group. This avoids a regularity assumption on the answers.

By the triangle inequality and the bound 1, primes of total weight at least $\eta W$ with $\eta=\delta/2$ have a local correlation at least $\delta/2$ in magnitude. For each prime define
$$
   C_p(t,\lambda)=p^{-1}\sum_{j=0}^{p-1}g_{pj}
                                  e((t+\lambda)j/p)
       \quad (0\le t<p,\ 0\le\lambda\le1).
$$
The correct pair is $t=-k/N\bmod p$ and $\lambda=k/N$ as a real number. For every $t$ check a grid of mesh at most $\delta/128$ including the endpoints in $\lambda$. The derivative is bounded in absolute value by $2\pi$. Approximate each magnitude to additive error at most $\delta/32$ and keep $-Nt\bmod p$ if some estimated value reaches $3\delta/8$. All desired residues survive and any retained label has true supremum at least $\delta/4$. The precision needed is polynomial by Taylor approximation after reduction of the phase to one turn.

A uniform list size bound follows from Parseval. At each $\lambda$ the sums over $t$ of $|C_p|^2$ and $|\partial_\lambda C_p|^2$ are at most 1 and $4\pi^2$ respectively. Integrating the derivative of $|C_p|^2$ and using Cauchy–Schwarz gives
$$
     \sum_t\sup_{0\le\lambda\le1}|C_p(t,\lambda)|^2
      \le 1+2\int_0^1\sum_t|C_p\,\partial_\lambda C_p|\,d\lambda
      \le1+4\pi<14.
$$
Thus each prime gives at most $D=\lceil224/\delta^2\rceil$ residues. The same integer $k$ occurs modulo primes of weight at least $\eta W$.

## 6. Finish with an integer polynomial

Use $n=\lceil4D/\eta\rceil$ and require $W>2n(b+1)/\eta$ in section 4. For $Q=\prod p$ form a monic polynomial of degree $D$ modulo $Q$ by taking the product of the linear factors of each list modulo its prime, padding with powers of the variable. Apply the lattice construction of [note 28, section 4](28-disagreement.md). Its proof needs only an integer of size at most $N$, so it applies to a frequency without any primality requirement. In detail the unscaled rows are $QZ^j$ for $j<D$ and the monic polynomial times $Z^{j-D}$ for $D\le j<n$. Scale column $j$ by $N^j$. All resulting polynomials before scaling vanish at $k$ modulo the product of correct primes, of size at least $2^{\eta W}$. LLL produces a nonzero polynomial with evaluation bound
$$
        \sqrt n\,2^{(n-1)/4} Q^{D/n}N^{(n-1)/2}<2^{\eta W},
$$
using $\log_2 Q\le2W$ and the choice of $n,W$. Thus it vanishes at $k$ over the integers. List its integer roots and take gcds with $N$. See [Lenstra, Lenstra and Lovász](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf) for the lattice and polynomial factoring methods.

This gives a deterministic proper split for every residual integer with at least two distinct primes. All arithmetic, list lengths, query counts and lattice dimensions are polynomial in $b$. Recursion, primality and perfect-power checks reduce the original decision to [the local valuations](01-signatures.md). Equations (3)–(6) explain precisely why the auxiliary grids do not have to enumerate the $N$ residues.

## 7. The computational question left by the proof

There is no need to evaluate any individual phase to exponential relative accuracy. It would suffice to distinguish $|T_N(a)|$ above $\exp(1/32)$ from values below $\exp(-1/32)$ on the indicated list, allowing the exceptional mass. Formula (1) uses the same two cutoffs multiplied by $\sqrt N$. A bounded observable with enough signed correlation in (5) would also suffice.

The public Salié formula still sums over up to $N$ terms. The number of summands in the root formula is $2^s$, and even finding its terms in the two-prime case can reveal factors. A sampling argument that treats the terms as independent bounded observations would lose a factor of order $\sqrt N$ in the mean at the target scale. The deterministic sample above skips the long list of **outer inputs** $a$. It does not skip the inner evaluation at such an input. The finite computations and their costs are in [note 51](51-grid-experiments.md).

## 8. The converse for the coarse decision

A convenient promise version asks for $+1$ at $F>1/32$ and $-1$ at $F<-1/32$, with either sign acceptable in the gap. Section 6 reduces deterministic factoring to that promise problem, making only calls for which behavior in the gap is immaterial. Conversely **factoring computes this coarse bit in deterministic polynomial time**. Given the factors, form the $E_i$ by ordinary modular inversions. Compute each real factor $2\cos(2\pi aE_i/N)$ to absolute error $2^{-3b-10}$ as a dyadic rational by reducing the angle first and using the Taylor series. The necessary digits of $\pi$ can be generated by the alternating arctangent series and Machin's formula. Multiply the dyadic factors exactly. The product error is at most
$$
                s\,3^{s-1}\,2^{-3b-10}<1/128
$$
by telescoping. Both $e^{1/32}-1$ and $1-e^{-1/32}$ exceed $1/128$, so threshold one gives the required sign. No logarithm or equality comparison of arbitrary algebraic numbers is needed. The full input and product lengths are polynomial.

Thus this **coarse** comparison and factoring are polynomial-time equivalent under deterministic oracle reductions, with the forward direction using the nonadaptive grids at each split. The proof does not show that deciding an exact equality at unbounded precision is equally easy from the factorization. It also does not give a reduction from general factoring to the original two-binomial predicate on every integer. The previously established reverse direction for that predicate is the [semiprime result](02-linear-reduction.md).

## 9. A preliminary interval approach and its limitation

We also tried replacing the moving root cutoff of [note 46](46-quadratic-digits.md) by fixing the fraction of the interval and changing the modulus. For example, take $M=2^{k+1}N$, $k\ge2$, and count roots in $[0,M/8)$. Below $M/2$ the condition at two is exactly $y\equiv\pm1\bmod2^k$ because the two even neighbors of an odd root differ by two. Thus for each root $x$ modulo $N$ the two prospective positions are
$$
           x+N[(\pm1-x)N^{-1}]_{2^k}.
$$
One counts the ones below the cutoff. This gives a combination of high bits of two translated words for each $x$. It did not give a general way to identify the individual words. For example $N=15$ and $N=143$ give the same six parities $0,1,1,0,0,1$ at $k=2,\ldots,7$ despite different nontrivial roots. This short coincidence gives no lower bound.

There is an exact result if multiple coarse intervals are allowed. Take a small odd prime $p\nmid N$ and let $v_r$ be the parity of the number of roots in $[0,N)$ congruent to $r\bmod p$. The parity in the $j$th interval $[jN,(j+1)N)$ for modulus $pN$ is
$$
                      v_{1-jN}+v_{-1-jN}\pmod2.
$$
Each root modulo $N$ has a unique candidate in that interval and the two residues at $p$ are distinct. These are all cyclic first differences with step two. Their kernel consists of constant vectors. The additional condition $\sum_r v_r=0\bmod2$ fixes the constant because the number of roots is even and $p$ is odd.

When $N$ has exactly two distinct odd prime factors, remove the contributions at $1,N-1$. The remaining pair is $x,N-x$. Two visible positions give $(2x-N)^2\bmod p$ immediately. If both positions cancel then that square is zero modulo $p$. Combining such squares over small primes of product above $N^2$ recovers the integer square, then the smaller root by an integer square root. A prime dividing $N$ itself gives a split directly. This approach leaves the cost of the coarse parity queries and the issue of separating many simultaneous root pairs. The logarithmic method treats all primary components without such pairing.
