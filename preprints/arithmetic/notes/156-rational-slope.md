# A small modular slope can be recovered over the rationals

Research derivation • 14 December 2026 • following the independent lead investigation

This is an extension for **arbitrary** affine forms. It removes every order-one branch of degree at least four as an obstacle to a product exponent of $1/6$. For the specific coefficient problem, [note 157](157-small-line.md) uses extra size information to settle the cubic too.

## 1. A slope lemma

Use the notation of [note 155](155-growing-projection.md). Assume $H_1=x\ge H_2=y\ge1$, $Z=xy\le N^{1/6}$, $F=X+aY+c$ with $a$ a unit modulo $N$. Let $C$ be a primitive irreducible polynomial of degree $e\ge4$, with $C(P)=0$ at the sought point, and $F\mid C\bmod N$. Then we can split in deterministic polynomial time or conclude
$$
                                B\ge Z^2/4.                       \tag{1}
$$
For the proof assume $B<Z^2/4$. Any term of degree $e$ with $X$-exponent at least two would have weight at least $x^2y^2$. Thus the highest part is
$$
                            dXY^{e-1}+hY^e.
$$
Substitution of $X=-aY-c$ gives $h=ad\bmod N$. As both coefficients have size less than $N$, $d$ cannot be zero. Take any proper gcd from $d$ and otherwise invert it modulo $N$. We have a rational slope $\lambda=h/d$ representing $a$.

If the degree in $X$ is at least three then $x^3\le B$ gives $x\le y^2$. The variable part of $dF(P)$ modulo $N$ can be written $du+hv$, of size at most $2B/y^{e-1}<x^2/(2y)\le Z$. Search with constant term $dc$ using [the univariate result](08-two-intervals-and-small-roots.md). The gcd is unchanged by the unit $d$.

Otherwise only $X$-exponents through two occur. Denote the degree $e-1$ part by $n X^2Y^{e-3}+rXY^{e-2}+jY^{e-1}$. For $e\ge5$ we have $n=0$ by its weight. In all degrees comparison of the next coefficient gives
$$
                      c\equiv \rho=(j-r\lambda+n\lambda^2)/d
                      \pmod N .
$$
If $n=0$, the integer $d^2u+dhv+dj-rh$ represents $d^2F(P)$ modulo $N$. It is a nonzero multiple of $g$, since $g<N$. Its magnitude is at most
$$
             4B^2/(xy^{2e-2}) < x^3/(4y^2)
                 \le Z^3/4\le\sqrt N/4 <g,
$$
a contradiction. The only remaining case has $e=4$ and $n\ne0$.

## 2. A modular coefficient forced to vanish exactly

Write the degree-two part as $mX^2+sXY+k$. After substitution, the coefficient of $Y^2$, clearing denominators, gives the integer
$$
 E=d^4(k-s\lambda+m\lambda^2-r\rho+2n\lambda\rho)
   =d^3\big[(dk-rj)+(r^2+2nj-ds)\lambda
                +(dm-3nr)\lambda^2+2n^2\lambda^3\big].
$$
It is divisible by $N$. Bounding each term with the weights of its coefficients gives
$$
             |E|\le 12 B^5/(x^4y^{14})
                     <12 Z^6/(4^5 y^{10})<N .
$$
Thus $\lambda$ is an exact rational root of the bracketed cubic. Write it in lowest terms $H/D$ with $D>0$. We have $D\mid d$ in absolute value, hence $D$ is a unit modulo $N$. The rational root theorem gives $D\mid 2n^2$ as well.

Put $z=\lambda y/x$ and $U=|n|x^2y/B$, with $0<U\le1$. After substituting $\lambda=xz/y$ multiply the cubic by $xy^5/B^2$. Its leading coefficient is $2U^2$ and its other coefficients have magnitudes at most $2,4,4$ respectively, in order of increasing degree. The elementary root bound gives $|z|\le1+2/U^2\le3/U^2$. Consequently
$$
              |Du+Hv|\le Dx(1+|z|)
                    \le 8B^2/(x^3y^2)
                    < Zy/2\le N^{1/4}/2.
$$
The known constant term $Dc$ now leaves another univariate split. This proves (1). No smoothness assumption entered.

## 3. How far this goes for an arbitrary line

Assume $(2^{18} Z)^6\le N$. Start with degree ten and multiplicity three. The determinant exponents are $62,220$ in dimension 66. The scaled first 1-norm is at most
$$
 \sqrt{66}\,2^{65/4}N^{62/66} Z^{220/66}
 \le \sqrt{66}\,2^{65/4-60} N^{148/99}<2^{-40}N^{3/2}.
$$
It vanishes at the point. Each primitive factor has $B<2^{-20}N^{3/2}$ by Mahler measure. For $t\ge4$ use a nonzero ordinary partial of magnitude at most $660 B<g^3$. The remaining orders are $0,1,2,3$ with $t\le e$ by primitivity in the unimodular coordinates.

Use [note 155, sections 3–5](155-growing-projection.md) with $d=5040\lceil b/5040\rceil$ and the same $\theta$ rule. Replace $7/48$ by $1/6$ in $T$. Use the same bounds for $t=0$, for order-one conics and singular cubics, and for order two. At $t=1,e\ge4$ take $(a_0,c_0)=(2,0)$ by (1). At $t=3$ take $(0,5/4)$ by [the matrix lemma](154-line-derivative.md). The charge $15s$ in (7) of note 155 suffices since $16\cdot660\cdot2^{3/2}<2^{15}$.

For a smooth cubic of order one, attempt the projection whenever
$$
                         B\ge 2^{13} Z^3 N^{-1/8}.                \tag{2}
$$
In the cost calculation take $(a_0,c_0)=(3,-1/8)$. Compared with the convention in (7) of note 155 this gains $28s$ bits. Here $V=3d-2>0$ and $T=5/24-5d/16$. The [37 rational checks](slope-padding.csv) verify the polynomial positivity test (8) in note 155 on every other row with padding at most 17. On this row replace $18V$ in that test by $28s$, even discarding the positive padding $18V$ from the box. The resulting coefficients in $d-120$ are strictly positive. Thus (2) suffices.

It follows that, under the point promise, failure of this procedure to split requires a smooth cubic of order one through the point with
$$
               2^{-52/12} N^{1/6} Z\le B<2^{13} Z^3 N^{-1/8}.
$$
The left inequality is the cubic determinant in [note 152](152-curve-volume.md). This is a reduction of the outstanding case for general affine data. The right inequality is a limitation of the present proof. There is no assertion that a difficult instance attaining it exists.

## 4. Coefficient checks

I repeated the independent investigator's check of the quartic identities on [25,380 coefficient tuples](slope-identity.csv) over eleven odd composite moduli. There were 738 multiples of $N$ and 71 exact zeros of $E$. At each exact zero the denominator and height inequalities passed at five pairs of radii. The largest observed value of $\max(|H|y,Dx)x^3y^2/B^2$ was $1/3$. The test uses the maximum over the eight coefficients occurring in these estimates. Additional terms can only increase the true $B$. The tuples were generated for checking algebra, without imposing all the conditions on the curve or the point. The [replay guide](REPLAY.md) records the procedure.
