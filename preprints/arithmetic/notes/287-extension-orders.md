# Extending the obstruction to growing finite fields

Research derivation and finite checks • 15 December 2026

A modular power search could use an element in an extension of the hidden prime field. Then the order may divide $p^r-1$ without dividing $p-1$. The substitution $N\mapsto q$ from [note 286](286-power-obstruction.md) is no longer justified. There is a replacement that still removes the hidden prime from the proposed exponent.

## 1. A resultant that depends only on the other prime

Use the balanced random prime model and size parameter $b$ of note 286. Let $F$ be a nonzero integer polynomial of polynomial degree and coefficient bit lengths, fixed for the size. Let $G$ be monic of polynomial degree and coefficient bit lengths with no complex root of unity as a root. Consider **any** nonzero root $\alpha$ of $G$ over an algebraic closure of $\mathbb F_p$. Let $r$ be its field degree, $m$ its multiplicative order. Thus $r\le\deg G$ and $m\mid p^r-1$.

If $\alpha^{F(N)}=1$, then
$$
       \boxed{\quad m\mid D_r(q),\qquad
       D_r(q)=\operatorname{Res}_Z(Z^r-1,F(qZ))
                    =\prod_{\omega^r=1}F(q\omega).\quad}         \tag{1}
$$
Indeed the two integer polynomials have a common zero $Z=p$ modulo $m$. The resultant is an integer polynomial combination of those polynomials by the adjugate identity on their Sylvester matrix. Evaluation at $p$ proves divisibility even for composite $m$.

For all $r$ together at most $\deg F$ positive $q$ can make a resultant zero. Such a $q$ is the complex absolute value of a root of $F$. Otherwise, if $\deg F=l$ and the maximum absolute coefficient is $H$, the bit length is bounded by a constant plus
$$
                  r\big(\log_2((l+1)H)+l\log_2(2X)\big).
$$
Fix constants $C\ge1, R\ge0$ so that the bit lengths are $O(b^C)$ and $\deg G\le O(b^R)$. We prove that the probability of **any** such root giving a hit is at most
$$
                      X^{-1/(2(C+R)+1)+o(1)}.                     \tag{2}
$$
A polynomial number of tests with uniform bounds is allowed. One may also specialize a polynomial base description at $N=0$ when its coefficients are polynomials in $N$, since that is the actual reduction at every $p\mid N$. The assumptions on $G$ must then hold for the specialization.

## 2. Small orders and large prime divisors

Set $U=X^\theta$ with $0<\theta<1/2$. If any such order is at most $U$, then $p$ divides the nonzero integer
$$
                  \prod_{1\le k\le U}\operatorname{Res}(Z^k-1,G).
$$
Its bit length is at most $O(U^2\log(2+\sum_i |G_i|))$ by multiplying the bounds on the unit circle. These primes have probability $X^{2\theta-1+o(1)}$. We henceforth fix $q,r$ outside the zero exceptions and abbreviate $D=|D_r(q)|$.

If $m$ has a prime divisor $z>U$, that prime divides $D$ and $p^r=1\bmod z$. There are polynomially many possible $z$, each allowing at most $r$ residue classes. The probability cost is at most $X^{-\theta+o(1)}$. If all prime factors of $m$ are at most $U$ but $m>U$, multiply prime factors including multiplicities until the product first exceeds $U$. This gives a divisor $d$ of $D$ in $(U,U^2]$ satisfying $p^r=1\bmod d$. In particular $d<X$. This intermediate divisor avoids an error that would result from treating $X/d$ as an upper bound on a residue count for $d$ much larger than $X$.

## 3. Counting roots with variable degree

Let $\rho_r(d)$ count the roots of $z^r=1\bmod d$. For every fixed $0<\lambda<1/(C+R)$,
$$
                 \sum_{d\mid D}\rho_r(d)d^{-(1-\lambda)}
                                      \le X^{o(1)}.             \tag{3}
$$
To prove this, set $\sigma=1-\lambda$. For an odd prime $z$ the number of roots modulo $z^k$ is at most $\gcd(r,z-1)z^{\nu_z(r)}$. There are at most the first factor many roots modulo $z$. In the kernel of reduction, raising $1+z^a u$ with $z\nmid u$ and $a\ge1$ to the power $r$ increases the valuation of its difference from 1 by $\nu_z(r)$, by the binomial theorem. At 2 the same argument on $1\bmod4$ and the sign gives at most $2\cdot 2^{\nu_2(r)}$ roots. By CRT the sum in (3) is bounded by
$$
         2r\prod_{z\mid D,\ z\ \mathrm{prime}}
         \left(1+\frac{\gcd(r,z-1)}{z^\sigma-1}\right).
$$
Take $Y=b^{C+R}$. The contribution to the log from $z>Y$ is $O(b^C b^R Y^{-\sigma})=O(Y^\lambda)$. For $z\le Y$, overcount by all integers $2\le n\le Y$ and write $\gcd(r,n-1)=\sum_{e\mid r,\ e\mid n-1}\varphi(e)$. For each $e$, summing $(1+ke)^{-\sigma}$ over $1\le k\le Y/e$ costs $O_\lambda(Y^\lambda/e)$. The total log contribution is $O_\lambda(Y^\lambda\tau(r))$. Here $\tau(r)=b^{o(1)}$ uniformly for $r\le O(b^R)$. For any $\epsilon>0$, the bound $k+1\le z^{\epsilon k}$ holds for large primes for all $k$, and the finitely many small primes cost a constant each. This proves the divisor bound and (3), since $Y^\lambda b^{o(1)}=o(b)$.

The probability of a qualifying intermediate divisor is at most a logarithmic factor times
$$
        \sum_{\substack{d\mid D\\ U<d\le U^2}}\frac{\rho_r(d)}d
                        \le U^{-\lambda} X^{o(1)}.
$$
Sum over polynomially many degrees. Balancing the small-order and intermediate-divisor costs at $\theta=1/(2+\lambda)$ and taking $\lambda$ arbitrarily close to $1/(C+R)$ proves (2).

## 4. Scope and tests

The obstruction covers fixed non-torsion algebraic bases with polynomial-size defining data and single polynomial exponent differences. It does not cover unrestricted sums of powers, adaptive construction of an algebra from the bits of $N$, or groups whose orders vary through a prime-dependent trace. A complex root of unity of $G$ would make the small-order resultant proof fail. For example $G=Z-1$ always supplies a collision, which by itself separates no primes.

The [extension table](extension-hits.csv) tested $G=Z^d-Z-1$ for $2\le d\le8$ and $F(Z)=2(Z^2-j)$ for $1\le j\le16$. A root of unity $z$ of $G$ would have $|1+z|=1$, forcing $z$ primitive of order three. Then $1+z=-z^2$ is not a power of $z$. Each modular irreducible factor contributed one representative. Of 46,368 tests, 25,712 used a degree above one. All 992 hits satisfied (1), including 67 extension hits. There were 1,181 positive divisibility tests, so the proposed sufficiency test gave 189 false positives. The asymptotic claim follows from the proof, not from the small test frequencies.
