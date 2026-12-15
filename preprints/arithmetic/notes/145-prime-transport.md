# Transport of prime-pair counts at fixed product frequencies

Research derivation • 14 December 2026

This estimate supports [the simultaneous certificate theorem](144-product-conditioning.md). The proof uses a rescaling which preserves the product, the area element and the contribution of any exceptional real character after summing over residues. It also permits a few prescribed digits in the reciprocal of each new prime. The combination allows a comparison of two different possible splits of the same real product using counts of actual prime pairs.

## 1. Estimate

Use $X=2^w$, $L=\log X$, $E=\exp(\eta\sqrt L)$ for a sufficiently small fixed $\eta>0$, and $e(t)=\exp(2\pi\mathrm i t)$. For an axis-parallel rectangle $R\subset (1/2,1)^2$ let
$$
 M_\alpha(R)=X^{-2}
 \sum_{\substack{p,q\ \mathrm{prime},\ p\ne q\\(p/X,q/X)\in R}}
       (\log p)(\log q)e(\alpha pq).
$$
Let $R'$ be its image under $(u,v)\mapsto(\lambda u,v/\lambda)$ for any $\lambda>0$ keeping it inside the square. In $R'$ allow a prescription of zero, one or two distinct bits at each coordinate. A bit for prime $p$ has the form
$$
   \lfloor 2^k/p\rfloor\bmod2,\qquad
                 E^{100000}\le 2^k/X\le X .
$$
Write $r$ for the total number of prescribed bits and $M_\alpha^*$ for the restricted sum. Then uniformly in the real frequency, the allowed rectangles and the prescriptions,
$$
            M_\alpha^*(R')=2^{-r}M_\alpha(R)+O(E^{-80}).          \tag{1}
$$
This is an absolute error on the scale $X^2$. It does not carry a single factorization to another factorization of exactly the same integer.

## 2. The one-dimensional arithmetic input

Set $D=E^{200}$. For a reduced residue $a\bmod d$, $d\le D$, and any interval $J\subset(1/2,1)$, the prime measure with mass $\log p/X$ at $p/X$ in that class agrees on $J$ to $O(E^{-2000})$ with
$$
 d\nu_a(u)=\frac{1}{\varphi(d)}
     \left(1-\sum_{\chi}\chi(a)(Xu)^{\beta_\chi-1}\right)du.       \tag{2}
$$
The sum retains the possible exceptional real nonprincipal character terms at modulus $d$, one zero per exceptional character. An empty sum is allowed.

Here is the uniformity justification. Use the [prime number theorem in progressions with the exceptional term, Proposition 11.1 and (11.6)–(11.7)](https://metaphor.ethz.ch/x/2018/hs/401-3100-68L/IANTnotes2018.pdf#page=82) with weights $\Lambda$. In the smooth version the errors after division by $X$ are $O_f(\exp(-c\sqrt L))$ with absolute $c>0$ in the stated range. On a fixed compact support inside $(0,\infty)$ they are bounded by a constant times a fixed finite derivative norm of $f$ times $\exp(-c'\sqrt L)$ for some $c'>0$. To see this last point without tracking the proof's constants, multiply the error functionals by $\exp(c'\sqrt L)$ with $0<c'<c$. These continuous linear functionals on the complete space of smooth functions supported in $[1/4,2]$ are pointwise bounded. The closed sets where all their absolute values are at most $n$ cover the space. By Baire one contains a neighborhood of some function. Subtract that function and rescale to get a uniform bound by finitely many derivative seminorms.

Smooth the interval at width $\exp(-c''\sqrt L)$ for sufficiently small $c''>0$. Derivatives of order $m$ cost $O_m(\exp(mc''\sqrt L))$. The endpoint errors are bounded even by counting all integers within that width with weight at most $\log(2X)/X$. The densities in (2) are bounded absolutely since the number of characters is at most $\varphi(d)$. Proper prime powers contribute $O(X^{-1/2}L^2)$. Now choose $\eta$ sufficiently small for (2) and the modulus range. This also explains the use of logarithmic weights. Transforming away those weights separately on the two axes would spoil the exact scaling of the main term.

With $s\le2$ distinct prescribed bits in this coordinate we claim that the measure agrees with $2^{-s}d\nu_a$ on $J$ to $O(E^{-900})$. We give the frequency estimate explicitly since the reciprocal arguments here can be larger than in [note 31](31-reciprocal-phases.md).

## 3. Cancellation for the marked prime sums

For every linear twist $\theta n$, and
$$
       E^{100000}/2\le F=|z|/X\le 4XE^{2400},
$$
one has
$$
  X^{-1}\left|\sum_{n/X\in J}\Lambda(n)e(z/n+\theta n)\right|
                       \ll E^{-2100}.                            \tag{3}
$$
For a subinterval of $m\asymp M$ with $G=|y|/M>0$ the [second derivative estimate, Graham and Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf#page=8) gives
$$
 M^{-1}\left|\sum_m e(y/m+\theta' m)\right|
                    \ll \sqrt G/M+1/\sqrt G .
$$
The linear twist disappears upon differentiation.

Use the convolution identity
$$
 \Lambda=\Lambda_{\le V}+\mu_{\le U}*\log
       -\mu_{\le U}*\Lambda_{\le V}*1
       +(\mu_{>U}*1)*\Lambda_{>V},
 \qquad U=V=\lfloor X^{1/5}\rfloor .
$$
This follows by $\log=1*\Lambda$ and $\mu*1$ being the convolution identity. The first term vanishes here. In the next two terms the outer factor is at most $X^{2/5}$, so the inner length scale is at least a constant times $X^{3/5}$. Use the preceding estimate with $G\asymp F$ and partial summation for a logarithm. The normalized bound is
$$
     \ll L^{O(1)}(X^{-1/10}E^{1200}+E^{-50000}).
$$
The outer coefficients are bounded by $1$ or $\log n$ according to the term.

For the last term take dyadic ranges $m\asymp M$, $l\asymp H$ with $MH\asymp X$, $M\ge H\gg X^{1/5}$, interchanging names as needed. Each coefficient sequence has squared norm bounded by its length scale times $O(L^3)$ since its absolute value is bounded by the divisor function or by a logarithm. The divisor second moment follows by counting pairs of divisors $a,b$ with weight $1/\operatorname{lcm}(a,b)$ and summing over their gcd.

Divide the shorter range into blocks of length $K=\lfloor H E^{-12000}\rfloor$. Apply Cauchy–Schwarz over blocks and then in $m$ to remove the longer variable's weight. After expanding a block square, diagonal terms cost $O(L^{O(1)}/K)$ in the squared normalized bound. For a shift $1\le h<K$ in $l$, the new reciprocal parameter in the $m$ sum is
$$
            G\asymp Fh/H.
$$
The intersection of the two product restrictions is still an interval in $m$. For each shift the sum of absolute products of the two shorter weights over all blocks is $O(H L^3)$ by Cauchy–Schwarz. Dividing by $(MH)^2$, the squared bound is therefore
$$
 \ll L^{O(1)}
 \left(\frac1K+\frac{\sqrt{FK/H}}{M}+\sqrt{\frac H{FK}}\right).
$$
Here the block count is $O(H/K)$ and $\sum_{h\le K}h^{-1/2}\ll\sqrt K$. As $M\gg\sqrt X$ the middle term is $O(E^{-4800})$ and the last is $O(E^{-44000})$. The first is smaller than any fixed inverse power of $E$ for sufficiently large $X$. Taking square roots and absorbing logarithms and dyadic sums proves (3).

Restrict to a residue by additive orthogonality, which averages linear twists with total coefficient norm one. Remove proper prime powers as above. A prescribed bit is a half-circle indicator on $\{2^{k-1}/p\}$. Use Fejér smoothing of order $\lfloor E^{2400}\rfloor$ with boundary width $\rho=E^{-1000}$. For precision, a nonnegative majorant is the convolution of the enlarged interval with the normalized kernel, plus $O(1/(\rho E^{2400}))$. A minorant uses the contracted interval and subtracts the same tail allowance. The tail follows by bounding the kernel at distance $t$ by $O(1/(E^{2400}t^2))$. The difference of the two polynomials is nonnegative, of mean $O(\rho)$, and each polynomial has coefficient norm $O(1+\log E)$ by the interval Fourier coefficients.

In a product of at most two majorants the reciprocal coefficient is $z=\sum h_k 2^{k-1}$. Every nonzero value satisfies (3) because the smallest power divides the sum. The zero terms give the integral of the polynomial product on a common unit circle with arguments multiplied by the appropriate powers of two. Two distinct binary digits of a uniform point are exactly independent, as can be seen by dividing into equal dyadic intervals. Hence this integral is $2^{-s}+O(\rho)$, even when there are nontrivial zero-frequency combinations. The majorants are uniformly bounded and the total excess over the exact indicator product is bounded by a constant times the sum of the majorant-minus-minorant differences. Apply (3) to these as well. This proves the marked form of (2).

## 4. Transferring the product frequency

By the pigeonhole rational approximation argument, choose coprime $a,d$ with $1\le d\le \lfloor X^2/D\rfloor$ and $|\alpha-a/d|\le 1/(d\lfloor X^2/D\rfloor)$.

If $d>D$, each rectangle sum, even marked, has absolute value
$$
              \ll L^{O(1)}(1/d+1/X+d/X^2)^{1/2}.
$$
Indeed the weights on the two axes are separable and bounded by $L$. Apply Cauchy–Schwarz to one axis, remove its weights and expand the other square. After bounding the geometric progressions, the squared normalized bound is at most a logarithmic factor times
$$
       X^{-2}\sum_{|h|\le X}\min(X,1/\|\alpha h\|).
$$
The zero argument contributes $X$. On blocks of length at most $d/2$ the fractional parts have separation at least $1/(2d)$ since $|\alpha-a/d|\le1/d^2$. Thus the sum is $O((1+X/d)(X+d\log(2d)))$. Dropping or restoring the diagonal costs $O(L^2/X)$. This proves (1) for these frequencies.

For $d\le D$, put $\xi=X^2(\alpha-a/d)$, so $|\xi|\le2D$. Split both axes into units modulo $d$. In classes $h,k$ the phase is
$$
                    e(ahk/d)e(\xi uv).
$$
Use (2) and its marked version to replace each coordinate measure by its density. One-dimensional partial summation on each axis in turn loses at most $O(1+D)$ times the interval error, as the other measures have bounded total variation and the phase has that variation on a line. After summing $d^2$ errors we lose at most $O(D^3 E^{-900})$. Primes here exceed $d$ and the diagonal is negligible.

The remaining finite sum over residues is particularly useful. For any characters $\chi,\psi$ on the units, including the principal one,
$$
 \sum_{h,k} e(ahk/d)\chi(h)\psi(k)
  =\sum_y e(ay/d)\psi(y)\sum_h\chi(h)\overline{\psi(h)}.
$$
It vanishes unless the two characters coincide. Thus the density product in the integral retains only the principal pair and matching exceptional pairs. Each exceptional pair contributes a scalar times $(X^2uv)^{\beta_\chi-1}$. **All surviving terms depend on the coordinates only through $uv$.** The rescaling keeps that value and has Jacobian one. Its only effect on the main term is the prescribed factor $2^{-r}$. This proves (1).

The argument compares counts, with no algorithm for constructing an individual pair of primes in the target rectangle. It uses no conjecture about the zeros of Dirichlet functions.
