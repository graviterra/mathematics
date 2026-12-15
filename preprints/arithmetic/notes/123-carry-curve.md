# Recovering an unknown product carry by a second equation

Research derivation • 14 December 2026

In [note 122](122-paired-cubic.md) the product $W=rs$ is reconstructed by trying the few possible quotients on division by $U$. Here **the quotient can have exponentially many possibilities**. We recover the factors in polynomial time without trying them. The key is to retain the quotient as a variable, eliminate two other variables and use a weighted lattice on the resulting irreducible curve. Independence of the two equations is proved.

## 1. A wider direct decision theorem

Use the notation and prime-size promise (1) of note 122. Replace its two bounds (2) by
$$
  P\ge2^{16},\qquad \sqrt P\le U\le P,\qquad H^3\le P^2,\qquad
                         H^4\le P U^3.                           \tag{1}
$$
The same decisions are possible in deterministic polynomial time. For example take $P=2^{9v}$, $U=2^{5v}$, $H=2^{6v}$ with $v\ge2$. The allowable difference of the primes has scale $M^{1/3}$ and the first index is $i=13v$. The previous bound on $W/U$ can grow as $2^v$ here. This is a statement about the range of the algorithm. It implies no asymptotic count of prime pairs with prescribed digits.

### The curve

Since $F/U=H^2/(PU)\le P^{-1/6}$, the argument of section 2 of note 122 still gives $|\delta|<1$. Under equal first-level bits obtain $p=P-mU+r$, $q=P+mU+s$ with $|r|,|s|\le4F$ and $|m|\le 2H/U$. Put
$$
 L=P/U,\qquad D=U^2/P=U/L,\qquad w=M\bmod U,\qquad
 x=m^2,\qquad y=(rs-w)/U .
$$
Here $D$ is a positive integer because the scales are powers of two. The combined carry is
$$
 t_0=m(r-s)+y,\qquad
 t_0\equiv(M-w)/U\pmod L.
$$
There are only a bounded number of possibilities for this combined carry. Indeed
$$
 |m(r-s)|\le16H^3/(PU)\le16L,\qquad
 |y|\le 1+16H^4/(P^2 U)\le1+16\min(D,L).
$$
For the bound by $L$ use $H^4\le P^3$ from (1). For every candidate $t_0$ set $Z=(M-P^2-w-Ut_0)/P$. Formula (4) of note 122 gives
$$
                  S=r+s=Z+Dx .
$$
Since $(t_0-y)^2=m^2(r-s)^2$, the integer pair satisfies
$$
       \boxed{f(x,y)=x\big((Z+Dx)^2-4w-4Uy\big)-(t_0-y)^2=0.}       \tag{2}
$$
A root gives a proposed sum $2P+Z+Dx$ and a quadratic test against the product $M$.

The coefficient of $y^2$ is $-1$. The discriminant in $y$ is
$$
            4x\big((2P+Z+Dx)^2-4M\big).
$$
For a nonsquare $M$ this has a simple zero at $x=0$. It cannot be a square in $\mathbb Q(x)$. Thus $f$ is irreducible over $\mathbb Q[x,y]$, including for incorrect combined carries. Handle squares separately. This step is what will guarantee a nonzero resultant.

## 2. A weighted small-root lemma

Let $f$ have the form in (2), allowing an integer translation of $y$. Suppose $|x|\le X$, $|y|\le Y$ with integer bounds $X,Y\ge1$, $D\ge 2^{10}Y$. Then all integer solutions can be listed in polynomial time in the input bit lengths. This is an application of the bivariate integer small-root method. The particular shape and determinant are derived here. The lattice reduction and rational polynomial factorization used below are those of [Lenstra, Lenstra and Lovász](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf).

Give $x,y$ weights two and three. All terms in $f$ have weight at most six, with $x^3$ coefficient $D^2$ and $y^2$ coefficient $-1$. For $l\ge1$ use the monomials
$$
             I_l=\{(i,j)\in\mathbb Z_{\ge0}^2:2i+3j\le6l\}.
$$
Write $n=|I_l|=3l^2+3l+1$, $\rho=|I_{l-1}|=3l^2-3l+1$, $s_0=n-\rho=6l$. Scale the coefficient of monomial $x^iy^j$ by $X^iY^j$. Let $\Lambda$ be the full diagonal lattice of scaled integer polynomials. Inside it take the $\rho$ scaled multiples $x^iy^jf$ for $(i,j)\in I_{l-1}$.

These multiples, together with the monomials in $I_l$ of $y$-degree less than two, form an integer basis before scaling. Division in $y$ uses the unit leading coefficient and never increases weight. The multiples therefore span the full intersection of their real span with $\Lambda$. Project the remaining basis vectors orthogonally off this span to obtain a lattice $\Gamma$ of rank $s_0$. Its determinant is the volume of $\Lambda$ divided by the volume of the multiples, by orthogonalization.

In the matrix of multiples use the minor on the columns $(i+3,j)$ indexed by $I_{l-1}$. Ordering by $x$-degree makes it triangular since every other term has $x$-degree at most two. The volume of the multiples is at least the absolute determinant of this minor, namely
$$
                 (D^2 X^3)^\rho\prod_{(i,j)\in I_{l-1}} X^iY^j.
$$
Over $I_l\setminus I_{l-1}$ the sums of $i$ and $j$ are $9l^2-3l+1$ and $6l^2-3l+1$. For example sum over $j=0,\ldots,2l$, with $0\le i\le\lfloor(6l-3j)/2\rfloor$, and subtract the same sums at $l-1$. Consequently
$$
       \det\Gamma\le X^{6l-2}Y^{3l-1}(Y/D)^{2\rho}.                \tag{3}
$$
The $X$ exponent has dropped to linear in $l$. The loss from increasing the allowed range of $m$ therefore costs only a polynomial increase in the dimension.

Choose $l=16(1+\lceil\log_2(2X)\rceil+\lceil\log_2(2Y)\rceil)$. The base-two logarithm in (3) is at most $6l(l/16)-20\rho$. This is below $-s_0(s_0-1)/4-(s_0/2)\log_2 n$ since $l\ge48$, $\rho\ge 2l^2$ and $\log_2 n\le l$. LLL with parameter $3/4$ supplies a nonzero projected vector of Euclidean length below $1/\sqrt n$. The projection matrix is rational and can be computed with exact linear algebra. Clear a common denominator for reduction and retain the integer combination of the projected basis. Determinant bounds on the Gram minors show polynomial bit length since the dimension and input entries have polynomial bit length.

Lift that combination to an integer polynomial $g$ of $y$-degree at most one. The difference from the projected vector after undoing the scaling is a rational multiple of $f$ in the polynomial ring. At any indicated integer solution, the projected vector thus evaluates to the integer $g(x,y)$. The evaluation vector of normalized monomials has length at most $\sqrt n$, giving $|g(x,y)|<1$. Hence $g(x,y)=0$. Since the projection is nonzero and $f$ is irreducible of $y$-degree two, the resultant in $y$ is nonzero. Its degree and coefficient bit lengths are polynomial. Factor it over the rationals, list each possible integer $x$, then solve the quadratic in $y$ and check. This proves the lemma without an assumption of algebraic independence.

For (2) the global $y$ bound is at most $1+16D$. When $D<2048$ directly enumerate this bounded range and solve a cubic for each value. Otherwise cover it with a bounded number of intervals of integer radius $\lfloor D/1024\rfloor$ and translate their centers to zero. Translation preserves all needed coefficients and irreducibility. Take $X=\max(1,\lfloor 2H/U\rfloor^2)$. The lemma proves the claimed polynomial-time procedure. A factor can be verified on arbitrary inputs. A negative conclusion from lack of factors still requires the hypotheses of section 1.

## 3. A short certificate on favorable inputs

The full weighted construction gives a worst-case bound. A six-dimensional calculation often suffices. Remove the term $D^2 x^3$ from $f$, leaving coefficient vector $v$ on
$$
                       1,x,y,x^2,xy,y^2 .
$$
Form the lattice generated by $v$ and $D^2$ times each of the first five coordinate vectors. Its last component in $v$ is $-1$. A vector $g$ belongs to the unscaled lattice exactly when $g+g_6 v$ vanishes coordinatewise modulo $D^2$, indexing from one. Scale the six columns by $1,X,Y,X^2,XY,Y^2$. The determinant is $D^{10}X^4Y^4$.

For any nonzero vector with scaled one-norm strictly below $D^2$, the corresponding polynomial vanishes at every bounded solution of (2), by congruence and size. It has $x$-degree at most two, so cannot be a multiple of $f$. A failed norm test requires the wider method. Write $f=A(x)+B(x)y-y^2$ and reduce $g$ by adding $g_6 f$ to get $a(x)+b(x)y$. The elimination polynomial is
$$
                      A b^2-Bab-a^2 .
$$
It cannot vanish identically, by irreducibility. Its roots and the sum formula finish the test. This certificate is checkable with integer arithmetic even if its source is untrusted.

## 4. What was run

* [Constructed products](carry-lattice.csv) have $P=2^{48v}$, $U=2^{31v}$, $H=2^{32v}$ for eight $v$ from 6 through 32. In all eight, a single six-dimensional reduction produced a valid certificate and the resultant recovered the two intended factors. At $v=32$ the product has 3,073 bits and the true quotient $y$ is 715,827,882. The factors in this table are general integers. These are tests of the reconstruction equations only.
* [Certified prime examples](carry-primes.csv) at $v=4,5$ use the same scales with prime factors. Both yielded a certificate, a split and positive decisions for $M\mid C_{65v}^2$ and $M^2\mid C_{65v}C_{65v+1}$. Their residues were deliberately chosen to facilitate primality certificates.
* The short calculation was run with exact rational rounding. The first unmodified SymPy LLL attempt failed an internal reduction assertion. The successful tests used an in-process integer floor for rational numbers and checked every resulting vector independently by congruence and norm. No installed files were modified. The large weighted projection in section 2 was proved on paper and was not needed in these ten tests.

At larger gaps the combined carry $t_0$ can itself have too many lifts. If the fractional sum is far from an even integer, agreement of the two bits need not force two small remainders. The methods here do not resolve those cases or supply a universal factorization algorithm.
