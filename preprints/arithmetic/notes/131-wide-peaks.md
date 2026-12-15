# Wider detectable peaks when the square root is near a grid point

Research derivation by Astra Ultra with independent review • 14 December 2026

[Note 130](130-tuned-grids.md) controls the change in a square root caused by moving a half-gap by $V$ using $HV/P\le1$. Here the change can grow as a power. We give a separate theorem with an additional public alignment condition.

Suppose $M=pq$ for distinct odd primes $p<q$. Put $B=(q-p)/2$, $S=(p+q)/2$. Choose fixed rational exponents
$$
       3/4<h<5/6,\qquad \max(4h-5/2,3/2-h)<u<h .
$$
Let $P=2^a$, $H=\lfloor P^h\rfloor$, $U=2^{\lfloor au\rfloor}$, $D=U^2/(2P)$, $V=\lfloor\sqrt D\rfloor$. For sufficiently large $a$, $D$ is integral and divides $U$. Use the following hypotheses.
$$
  B\le H,\qquad |\sqrt M-P|\le H^2/P,\qquad
             \operatorname{dist}(\sqrt M,D\mathbb Z)\le\sqrt D .
$$
The last two conditions are public and testable by integer comparisons. On these inputs there is a deterministic polynomial-time procedure deciding $\operatorname{dist}(B,U\mathbb Z)\le V$ and recovering the factors on every hit. The aperture $V$ has exponent $u-1/2>1-h$, a power improvement over $P/H$ at the cost of the square-root condition. For example $h=0.80,u=0.79$ give $V$ of order $P^{0.29}$.

## 1. A second small offset

Choose $A_0$ the nearest multiple of $D$ to $\sqrt M$. Suppose $B=mU+v$ with $|v|\le V$, $m\ge0$. Put $x=m^2$, $A=A_0+Dx$, $z=S-A$. Then
$$
               x\le X=\lceil 4H^2/U^2\rceil,\qquad
               |z|\le Z=O(\sqrt D).
$$
Indeed expanding $\sqrt{M+B^2}$ to first order in $B^2$ costs at most $B^4/(8M^{3/2})$. Changing the constant to $A_0$ costs at most $\sqrt D$. Replacing $1/\sqrt M$ in the quadratic coefficient by $1/P$ costs $O(H^4/P^3)$ by the public bound. Replacing $B^2$ by $(mU)^2$ costs at most $V(2H+V)/(2P)$. Since $4h-3<u-1/2$, all these terms are $O(\sqrt D)$. For $\sqrt M\ge P/2$ and $H^4\le P^3\sqrt D$, $Z=8\lceil\sqrt D\rceil$ suffices. The fixed exponents guarantee these checks eventually.

Now $W=z^2-v^2$ is congruent to $M$ modulo $D$ because both $A$ and $mU$ are multiples of $D$. Try all lifts in $[-V^2,Z^2]$, a bounded list. Put $C=A^2-U^2x$ and $K=M-W$. Then
$$
   (C-K+2Az)^2=4U^2x(z^2-W).
$$
Equivalently the desired point lies on
$$
          g=4C z^2+4A(C-K)z+(C-K)^2+4U^2 xW=0 .                  \tag{1}
$$
This keeps the entire combined offset $z$ as a variable.

## 2. Irreducibility and a determinant

As polynomials in $x$, $C$ and $A$ are coprime since $A(0)=A_0\ne0$ and $C=A^2-U^2 x$. Also $K\ne0$ for these lifts at large $P$. The first two coefficients in (1) therefore have no common polynomial factor. The discriminant in $z$ is
$$
                16 U^2 x\big((C-K)^2-4CW\big).
$$
The bracket cannot vanish at zero. Vanishing would require $W=(A_0\pm\sqrt M)^2$, irrational because $M$ is nonsquare. Thus $g$ is irreducible over the rationals. Its integer content divides $4D^2$, the $x^2z^2$ coefficient. Divide out that content to obtain the primitive polynomial $g_0$. Its scaled coefficient on $z^2$ has magnitude
$$
                 W_0\ge A_0^2 Z^2/D^2\gg P^2/D .
$$

Use the projection argument of [note 123](123-carry-curve.md) with all monomials $x^i z^j$ of total degree at most $n$, and multiples of $g_0$ through degree $n-4$. These multiples form a saturated sublattice before scaling. Indeed an integer polynomial in their rational span is a multiple of the primitive $g_0$ over the integers by Gauss's lemma, with the correct degree bound. An integral basis extension can be obtained by Smith reduction, or one can compute a basis of the rationally projected lattice by clearing denominators and using Hermite reduction. These are ordinary polynomial-time integer matrix operations. See [Kannan and Bachem](https://doi.org/10.1137/0208040).

For the volume minor select the columns of the multiples corresponding to their $z^2$ term. Order by increasing $x$-degree and, within a tie, decreasing $z$-degree. This is triangular since $z^2$ is the first monomial of $g_0$ in that order. With $\rho=(n-3)(n-2)/2$ multiples and $s=4n-2$ projected dimensions, the projected determinant satisfies
$$
           \det\Gamma\le (XZ)^{2n^2+O(n)} W_0^{-\rho} .
$$
Indeed the sum of each exponent over the last four degree shells is $\sum_{j=n-3}^n j(j+1)/2$. Thus the decisive ratio is at most a constant times
$$
                 X^4 Z^4/W_0\ \ll\ X^4D^3/P^2
                        \ \ll\ P^{8h-2u-5}.
$$
The exponent is strictly negative. Taking $n$ proportional to the bit length makes the negative term of order $n^2\log P$ outweigh the boundary error $O(n\log P)$ and the LLL loss $O(n^2)$ in the log determinant comparison. The resulting projected vector has length below the reciprocal square root of the ambient dimension for large inputs. The same integer evaluation argument as in note 123 gives a nonmultiple vanishing at every bounded solution. Take the resultant in $z$, solve for possible $x,z$, and test $S=A+z$ against $S^2-M=B^2$. Any split permits checking the actual distance. In a finite implementation verify the vector norm and divisibility, falling back to direct search when the asymptotic bounds are insufficient.

The strict margin above uses the public proximity to a multiple of $D$. Without it $W$ could require a long lift list. This note is a proof on paper. The numerical certificates of note 130 concern its different, fixed-dimensional construction.
