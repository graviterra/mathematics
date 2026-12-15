# Reading digits of the reciprocal, square root and other powers

## 1. Why allow preprocessing?

[Note 32](32-bit-complexity.md) treats bits of $N$. The decoder in [note 02](02-linear-reduction.md) already uses an estimate involving $\sqrt N$. Could a few digits of the right elementary functions answer a hard middle question directly?

Fix a finite set of rational exponents $E$ and constant $C$. Allow an algorithm to read arbitrary bits of the integers
$$
   W(N)=\left\lfloor\sum_{\alpha\in E} c_\alpha N^\alpha\right\rfloor
                              \bmod 2^B,\qquad B\le Cb,           \tag{1}
$$
where the rational coefficients have numerators and positive denominators of at most $Cb$ bits. The decision tree can choose a fresh word and position at each step, using the input length, the fixed indices, and previous answers. It may have unlimited computation independent of the unknown $N$. Include $1$ in $E$ to read input bits. Ordinary division by $N$, scaled reciprocals, scaled square roots, and polynomial evaluations are examples. A modular inverse in a varying finite ring is a different operation.

**Result.** For the two choices and the balanced distribution of [note 32](32-bit-complexity.md), the following bounds hold with constants depending on $C,E$.

* Even with a fresh expression for each bit, a tree needs $\Omega(b/\log b)$ worst-case bit queries for constant advantage.
* With any fixed finite number of words, it needs $\Omega(b)$ queries. The words can depend on $b$. The same proof allows each new word to be chosen adaptively provided every path uses at most that fixed number of different words.

In each case below a sufficiently small constant multiple of the bound the advantage is exponentially small. Randomized trees obey the same bound. These are **information access models**. An unrestricted algorithm can use whole words, compare two words, or feed them into further operations.

## 2. An estimate for simultaneous powers

For a fixed finite set $D$ of real exponents outside the nonnegative integers, and a fixed degree bound $d$, consider the phase
$$
     R(n)=Q(n)+\sum_{\alpha\in D}z_\alpha n^\alpha,
     \qquad \deg Q\le d,\qquad F=\max_{\alpha\in D}|z_\alpha|M^\alpha.
$$
Let $M\gg S^{1/2}$ and assume $S^\eta\le F\le S^A$, for fixed $0<\eta<A$. Then for every subinterval of $[M,2M]$
$$
                \left|\sum e(R(n))\right|\ll M S^{-\delta}       \tag{2}
$$
for some $\delta>0$ depending only on the fixed parameters. The bound is uniform over the coefficients, including nearly cancelling sums.

To prove it, set $y=n/M$ and take an integer $k>\max(d,4A+2,2)$. Let $r=|D|$. The matrix mapping the normalized coefficients $z_\alpha M^\alpha$ to the derivatives in $y$ of orders $k,\ldots,k+r-1$ has entries
$$
   \alpha(\alpha-1)\cdots(\alpha-j+1)y^{\alpha-j},
                  \qquad j=k,\ldots,k+r-1.
$$
Factoring out powers of $y$ and the first $k$ falling factors leaves evaluation of monic polynomials of consecutive degrees $0,\ldots,r-1$ at distinct $\alpha-k$. The determinant is nonzero by Vandermonde. None of the first $k$ factors vanish. The inverse matrix is bounded on $1\le y\le2$. Therefore some derivative in the indicated range has magnitude at least $cF$ at each point. All these derivatives and the next are $O(F)$ and the polynomial has disappeared. A partition into a bounded number of sufficiently short intervals allows one fixed order $j$ on each with constant sign and size comparable to $F$ throughout, by the mean value theorem.

In the original variable that $j$th derivative has size comparable to $F/M^j$. Repeat the differencing proof of (4) in note 31 with $s=j-2$ shifts and
$$
 H=\left\lfloor\frac{M}{8j}
            \min\left(1,(S^{1/2}/F)^{1/s}\right)\right\rfloor .
$$
Here $H\gg S^{1/4}$ for large $S$ since $s>4A$. The effective parameter $F_*=F(H/M)^s$ is comparable to $\min(F,S^{1/2})$. Integration over the shift box and averaging $(H/h)^{1/2}$ as in note 31 give the normalized bound
$$
 \ll \left(H^{-1}+\sqrt{F_*}/M+F_*^{-1/2}\right)^{1/2^s}.
$$
All three quantities inside are bounded by fixed negative powers of $S$, giving (2). The differencing argument uses only shifts that remain in the chosen interval, so it also applies at its endpoints.

For the prime version let $n\in[3S/4,S)$ and define $F$ at scale $S$. With the same amplitude hypothesis we have
$$
                 \left|\sum_{p\ \mathrm{prime}} e(R(p))\right|
                         \ll S^{1-\delta'}                        \tag{3}
$$
for a possibly smaller fixed $\delta'>0$, on every subinterval. Here are the changes to section 4 of note 31.

* In Type I, substituting $n=ml$ gives a parameter comparable to $F$ at the inner scale $S/m\gg S^{1/2}$. Use (2), reducing $\eta$ slightly and increasing $A$ slightly to absorb constant factors.
* In Type II, after Cauchy–Schwarz, the amplitude for a pair $l_1,l_2$ at distance $t\ge1$ is comparable to $Ft/L$. Indeed $|l_1^\alpha-l_2^\alpha|\asymp_\alpha L^\alpha t/L$ by the mean value theorem, since each $\alpha$ is nonzero. The difference of polynomial parts is still a polynomial of bounded degree. Discard $t\le L S^{-\eta/2}$ and the diagonal by the trivial bound. Their total normalized squared contribution is at most a logarithmic factor times $S^{-\eta/2}+1/L$, using the coefficient norm estimate of note 31 for each difference. For the rest (2) applies with lower exponent $\eta/3$ for large $S$. The outer square root still gives a fixed power saving.
* Dyadic subdivisions, partial summation and removal of prime powers preserve a fixed power saving, establishing (3).

## 3. The otherwise dangerous cancellation

For any fixed finite exponent set, fixed $A_0$, real $|u_\alpha|\le S^{A_0}$ and a polynomial $P$ of fixed degree with arbitrary coefficients, put
$$
         \Phi(N)=P(N)+\sum_{\alpha\in D}u_\alpha N^\alpha .
$$
There is $\lambda>0$ depending only on these fixed parameters with
$$
           |\mathbb E_{\mathcal D}[(Y-\rho)e(\Phi(N))]|
                  \ll 2^{-\lambda b}.                            \tag{4}
$$

As in note 31 fix $q$ and expand the centered interval on $p$ with frequencies $1\le|h|\le\lfloor S^{1/9}\rfloor$. Its contribution to the phase is $hT/p$. Include $-1$ among the exponents, taking $u_{-1}=0$ if necessary. The coefficient of $1/p$ becomes
$$
                          hT+u_{-1}/q.
$$
It can be exactly zero for a particular $q$. Applying the previous estimate uniformly in $q$ without treating this case would be incorrect. Instead, for each fixed $h$ exclude the $q$ satisfying
$$
                 |hT+u_{-1}/q|< |h|T S^{-1/9}.
$$
Multiplying by $q$ puts all such integers in an interval of length at most $2S^{8/9}$ about $-u_{-1}/(hT)$. Among the primes this costs at most $O(S^{-1/9}\log S)$ of their weight. On the remaining $q$, the amplitude at scale $S$ is at least a constant times $S^{1/3}$ and at most a fixed power of $S$. Equation (3) gives cancellation, even in the presence of the other terms. The coefficient sum over $h$ is logarithmic. The smoothing error and exclusion of the diagonal are handled as before. The second term of $Y-a^2$ uses the same proof with $p,q$ exchanged. Replacing $a^2$ by $\rho$ costs a power-saving error by note 31. This proves (4).

The exceptional set calculation explains why a reciprocal of the product can sometimes line up with a reciprocal of a factor. One common frequency cannot maintain that alignment across many other factors.

## 4. A finite Fourier approximation to a digit pattern

Write $Z=\sum c_\alpha N^\alpha$ and $L=2^B$. A path that prescribes $t\ge1$ bits of one word in (1) asks for $g(\lfloor Z\rfloor\bmod L)$, with $g$ an indicator of a bit pattern. The discrete coefficient norm of $g$ is at most $(C_1 B/t)^t$ by (2) of note 32.

First we justify an exponentially fine grid for the discontinuities. Let $m$ be a common denominator of the fixed exponents. Every $Z$ can be written $D_0^{-1}\sum_{r=0}^{m-1} a_r N^{r/m}$ with integers $D_0>0,a_r$ of $O(b)$ bits, by clearing rational denominators and negative integer powers. There is a constant $C_2$ such that whenever $Z$ differs from a nearest integer $v$, $|Z-v|\ge2^{-C_2 b}$. To see this, the algebraic integer
$$
              w=\sum_{r=0}^{m-1}a_r N^{r/m}-D_0 v
$$
has degree at most $m$. All conjugates have magnitude $2^{O(b)}$ or less, since they replace the real $m$th root by a root of $X^m-N$. The product of the conjugates of nonzero $w$ is a nonzero integer up to sign, by its monic minimal polynomial. Thus $|w|\ge 2^{-O(b)}$. Dividing by $D_0$ gives the stated bound. This argument allows $N$ to be a perfect power and avoids assuming the degree is exactly $m$.

Choose a tiny **positive** shift $\xi=2^{-C_3b}$ below half the bound just obtained. Then $\lfloor Z+\xi\rfloor=\lfloor Z\rfloor$ even at exact integers, and $(Z+\xi)/L$ is at distance at least $\xi/L$ from every grid boundary modulo one. Define the circle step function $G(x)=g(\lfloor L\{x\}\rfloor)$. Convolving with the Fejér kernel of length $K=2^{C_4 b}$ gives a uniform error at the evaluation points of at most $2^{-2b}$ for a sufficiently large fixed integer $C_4$. The approximating values lie in $[0,1]$.

If $\widehat g$ denotes the discrete normalized transform, the absolute continuous Fourier coefficient of $G$ at $k$ is
$$
       |\widehat g(k\bmod L)|\,\left|\frac{\sin(\pi k/L)}{\pi k/L}\right|,
$$
interpreted continuously at 0. This follows by integrating over each grid cell. For a fixed residue of $k$ the sinc bounds sum to $O(1+\log K)$ for $|k|<K$. The convolution multiplies by weights at most one. The resulting phase expansion at $(Z+\xi)/L$ therefore has coefficient norm at most
$$
                  O(b)\,(C_1 B/t)^t.                             \tag{5}
$$
Every phase is covered by (4) with fixed parameters, since all multipliers have $O(b)$ bits. The expansion can be exponentially long. It is used to bound information, never generated by a proposed algorithm.

## 5. Decision trees

For a deterministic tree of depth $h\le b$, collect repeated probes on each path and discard contradictory paths. A leaf is the product of the pattern indicators on its different words. Replacing them with the approximations above changes the product by at most $h2^{-2b}$. Products of the phases add their exponents' coefficients, still bounded by a fixed power of $S$ for $h\le b$. Multiply the coefficient norms, and sum over at most $2^h$ leaves.

With fresh words throughout, the resulting norm is at most $2^{O(h\log b)}$. With at most $R$ fixed words per path it is at most
$$
               2^h (C_5 b)^R (C_6 R b/h)^h
$$
for appropriate constants, by $\sum t_j\le h$ and concavity of $t\log(C_6 b/t)$, enlarging constants to make the bound increasing. The zero-depth case is constant. Equation (4) and the total approximation error now prove the claims in section 1 using (1) of note 32.

## 6. Numerical controls

For $14\le b\le30$ and both index choices we tested all single positions and all pairs of positions in the low $b$ bits of
$$
               N,\qquad \lfloor 2^{2b}/N\rfloor,\qquad
                          \lfloor\sqrt{2^b N}\rfloor .
$$
For each choice of positions use the optimal binary decision table under the balanced distribution. The [34 rows](derived-digits.csv) cover 1,358,702 unordered product and index combinations. At $b=30$, repeated index 21, the best individual advantages for these three words were 0.016579, 0.026659 and 0.021944. Two reciprocal positions together attained 0.049245. At indices 21 and 22 no pair improved upon the best single position, with advantage 0.022317. Across 32 of 34 rows a pair strictly improved upon every single position.

These measurements use fixed pairs of positions. The theorem also allows adaptive trees. It gives no useful finite constant at these small sizes. See [replay](REPLAY.md) for the exact count formulas.
