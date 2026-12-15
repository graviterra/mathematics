# How many input bits have to interact?

This is a consequence of [the polynomial phase estimate](31-reciprocal-phases.md) for the original predicate, with no prediction oracle. It concerns **one fixed choice** of indices for each bit length. The proof works separately for the repeated and adjacent choices. It rules out particular computation models. A general polynomial-time algorithm can already afford to read the whole input and perform many nonlinear operations on it.

## 1. The distributions and advantage

Let $\mathcal D$ give equal weight to the products of distinct primes in $[3S/4,S)$ from note 31, where $S=2^{b/2}$. Let $\rho=\mathbb E_{\mathcal D}Y$ for the true answer $Y$. The balanced distribution first chooses a fair bit $y$, then samples from $\mathcal D$ conditioned on $Y=y$. Both classes have positive limiting proportions.

For a predictor $f(N)\in[-1,1]$ representing the mean sign of a guess, with $+1$ denoting yes, the advantage over a fair guess under the balanced distribution is exactly
$$
  \frac{\mathbb E[f\mid Y=1]-\mathbb E[f\mid Y=0]}4
       =\frac{\mathbb E_{\mathcal D}[(Y-\rho)f]}{4\rho(1-\rho)}.     \tag{1}
$$
Under $\mathcal D$ itself, success is at most $\max(\rho,1-\rho)+|\mathbb E_{\mathcal D}[(Y-\rho)f]|$. This follows by separating the mean of $Y$ in $1/2+\mathbb E[f(Y-1/2)]$.

In the notation of note 31 write $\epsilon_d=2^{-b/(18\cdot2^{d-1})}(1+b)^{O_d(1)}$, allowing a constant factor. Any representation
$$
 f(N)=\sum_\nu c_\nu e(P_\nu(N)),\qquad \deg P_\nu\le d
$$
on the promised inputs has covariance at most $\epsilon_d\sum_\nu |c_\nu|$. The estimate is uniform in the number of summands. An additive approximation error contributes at most its mean absolute value. For example, an arbitrary bounded function of $N\bmod R$ has such a representation at degree one with coefficient norm at most $\sqrt R$, by discrete Parseval and Cauchy–Schwarz. Even unlimited postprocessing of those residues gives exponentially small advantage when $\log_2 R\le(1/9-c)b$ for fixed $c>0$. Several residues together can be combined using their least common multiple.

## 2. Changing the basis from cyclic frequencies to individual binary digits

Let $\chi_T(x)$ be the sign of the parity of the bits in $T\subseteq\{0,\ldots,b-1\}$, numbered from the least significant end. We need a bound for its **cyclic** Fourier coefficient norm. Multiplying one estimate per bit would cost $(Cb)^{|T|}$. The gaps between bits give a stronger estimate.

For a word function $g$ on $m$ bits write
$$
 L(g)=\sup_{\xi\in\mathbb R}\sum_{k=0}^{2^m-1}
  \left|2^{-m}\sum_{x=0}^{2^m-1}g(x)e(-(k+\xi)x/2^m)\right|.
$$
On concatenated high and low words with a separate factor on each,
$$
 L(g_{\rm high}g_{\rm low})\le L(g_{\rm high})L(g_{\rm low}).
$$
Indeed for high length $s$ and low length $m$, write $x=2^m y+z$, $k=r+2^s t$ with $0\le r<2^s$. The high transform has shift $\xi$ at $r$ and the low transform shift $(r+\xi)/2^s$ at $t$. Sum absolute values first over $t$.

A consecutive interval on $m$ bits has $L\le C(m+1)$. The geometric progression at frequency $k+\xi$ gives the smaller of 1 and $1/(2\operatorname{dist}(k+\xi,2^m\mathbb Z))$, interpreted as 1 at zero. Summing by distance gives the harmonic bound. The sign of the top bit is a difference of two half intervals, so it has the same bound with an enlarged constant.

For $t=|T|\ge1$ discard unconstrained leading bits for the ordinary unshifted transform. The function is periodic in the remaining low word, so this does not change the sum of absolute coefficients. Partition the remaining digits into $t$ blocks, each starting at a selected bit and continuing down to just before the next one, or to the end. With block sizes $s_i\ge1$ summing to at most $b$, the ordinary cyclic coefficient norm is thus at most
$$
             \prod_i C(s_i+1)\le (C' b/t)^t.                     \tag{2}
$$
The identical estimate holds for the indicator of a prescribed bit pattern on $T$, using half intervals. The empty mask costs one.

## 3. Low-degree polynomials in the bits

There exist absolute constants $c,\lambda>0$ such that for every real multilinear polynomial $g$ of degree at most $cb$ in the bits with $\mathbb E_{\rm cube}g^2\le1$,
$$
                 |\mathbb E_{\mathcal D}[(Y-\rho)g]|
                           \le 2^{-\lambda b}                    \tag{3}
$$
for sufficiently large $b$. Here the cube average is uniform on **all** $b$-bit words including leading zeroes. A function of the bits extends automatically to this cube, and the input promise is only used to test correctness.

To prove (3) expand $g$ in the orthonormal binary characters $\chi_T$. Only $|T|\le cb$ occur. By Parseval the sum of absolute coefficients is at most $\sqrt{\sum_{t\le cb}\binom bt}$. Combine this with (2) and the degree-one case of note 31. The base-two logarithm of the resulting bound is
$$
       -b/18+O(\log b)+O(cb\log(2/c)).
$$
For the cardinality estimate one may use $\binom bt\le (eb/t)^t$ and sum the first $\lfloor cb\rfloor+1$ terms. A sufficiently small fixed $c$ proves the claim. Only an upper bound on the cube norm is required, so truncating a bounded function's Walsh expansion is allowed.

Consequences are as follows.

* Any adaptive classical decision tree asking at most $cb$ individual input bits has exponentially small balanced advantage. Its leaf indicators are products of literals of degree at most the depth. Mixtures of these trees satisfy the same bound by linearity. In particular any bounded-error algorithm in this bit-query model needs $\Omega(b)$ worst-case queries even with unlimited computation between queries.
* More generally a globally bounded polynomial in the bits giving constant advantage needs degree $\Omega(b)$. One must retain the bound on the entire cube or an appropriate norm bound. A polynomial permitted to explode away from the promised semiprimes is not covered by this argument.
* If a sign function is correct on all promised products, a nonnegligible part of its **uniform cube** squared Fourier mass must lie at linear degree. We quantify this next.

## 4. Bounded-depth circuits

The distribution $\mathcal D$ has density ratio at most $O(b^2)$ with respect to the cube. Indeed unique factorization and the prime number theorem give $\asymp 2^b/b^2$ distinct products. For a Boolean sign function $f$ let $g$ keep its Fourier coefficients of degrees at most $cb$ and write $W_{>cb}(f)$ for the remaining squared mass. Cauchy–Schwarz and (3) yield
$$
 \big|\mathbb E_{\mathcal D}[(Y-\rho) f]\big|
        \le 2^{-\lambda b}+O\big(b \sqrt{W_{>cb}(f)}\big).         \tag{4}
$$
Thus fixed positive balanced advantage requires $W_{>cb}(f)=\Omega(b^{-2})$. The same argument gives a polynomial lower bound on that mass for any fixed inverse-polynomial advantage.

For depth $D\ge2$ and size $m$ unbounded fan-in AND, OR and NOT circuits use [Avishay Tal's Fourier tail theorem, CCC 2017](https://doi.org/10.4230/LIPIcs.CCC.2017.15). For fixed depth the mass at degree $k$ or higher is at most $2^{-\Omega_D(k/(\log(2m))^{D-1})}$, using the usual depth convention with input negations. Substitution into (4) gives the necessary size
$$
 \boxed{\displaystyle
       m\ \ge\ 2^{\Omega_{D,K}((b/\log b)^{1/(D-1)})}}
$$
for balanced advantage at least $b^{-K}$, for any fixed $K>0$. The conclusion also applies to exact decision. It applies to nonuniform circuits since $b,i,j$ and any other fixed choices can be hardwired. A randomized mixture of small circuits cannot improve the uniform bound.

This lower bound does not include unrestricted threshold or parity gates. It is compatible with a polynomial-time algorithm and even with other bounded-depth models. No complexity separation for general factoring follows.

## 5. Finite measurements

[The frequency table](frequency-audit.csv) uses every $b=14,\ldots,42$ and both index choices. For each row it computes the best balanced advantage of an arbitrary function of $N\bmod m$ over $2\le m\le65$. Through 32 bits it also finds the best function of one chosen binary digit. The best function is allowed to know the full empirical distribution.

| Bits | Indices | Yes rate | Best residue advantage | Best single-bit advantage |
|---:|---:|---:|---:|---:|
|20|14, 14|0.204204|0.156423|0.152289|
|20|14, 15|0.567568|0.107308|0.107474|
|32|23, 23|0.244827|0.002348|0.010116|
|32|23, 24|0.540208|0.001897|0.013896|
|42|30, 30|0.249512|0.000078|unmeasured|
|42|30, 31|0.562443|0.000075|unmeasured|

There are 58 rows representing 2,784,573,556 unordered pair and index combinations, counted by residue histograms. Only the 2,932 combinations through 20 bits were checked by expanding actual coefficients. The single-bit part explicitly considered 4,747,772 combinations. The last three columns are separate numerical measurements of the **one-prime** sum (3) in note 31. They use finite grids, floating point and a few quadratic terms. The [replay guide](REPLAY.md) specifies the distinction between those measurements and the integer counts.

[The extension to reciprocal and root digits](33-derived-digits.md) addresses a limitation of the input-bit model. An algorithm may preprocess $N$ arithmetically before looking at any bits.
