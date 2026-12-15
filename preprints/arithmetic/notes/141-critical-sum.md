# Recovering just the factor sum on an arbitrary grid

Research derivation • 14 December 2026

The grid in [note 140](140-tangent-carries.md) needed a fixed relationship between the center and the spacing. Here the center is $\lfloor\sqrt N\rfloor$ and the spacing can be **any integer in a range**, including an odd number with unknown factorization. Two changes make this possible.

1. Divide the coefficients of a public polynomial by the spacing before substituting the hidden coordinates. Its remainder polynomial has small coefficients regardless of the location of the center.
2. Prove that the derivative of the factor sum vanishes along every allowed direction. Some coordinates may still move. The sum belongs to a finite, computable list even if the equations have infinitely many solutions.

[Note 142](142-grid-decisions.md) selects a grid using the requested binary index and gives a direct decision theorem.

## 1. The grid theorem

Write
$$
 N=pq,\quad 1<p<q,\quad P=\lfloor\sqrt N\rfloor,\quad
 S=(p+q)/2,\quad B=(q-p)/2,
$$
where $p,q$ are coprime and odd. Take integers $U,T\ge1$ with
$$
                P\le U^2,\qquad U^4\le P^3,\qquad
       U\ge 2^{288}T^{79},\qquad P/U\ge2^{288}T^{75}.              \tag{1}
$$
Set $R=T^2\min(\sqrt U,P/U)$. If
$$
            B=mU+v,\qquad 0\le m\le T,\qquad |v|\le R              \tag{2}
$$
for integers $m,v$, there is a deterministic polynomial-time split from $N,U,T$. For a product of two distinct odd primes this also decides whether (2) holds. Verify it after a split, and an exhausted complete search rules it out under (1). The theorem does not supply a guaranteed hit for arbitrary prime pairs.

For $U$ of order $P^{2/3}$ the aperture $R$ has order $P^{1/3}T^2$. Even the number of grid sites $T$ can grow as a power of $P$. At either end of the range from $\sqrt P$ to $P^{3/4}$ the aperture is of order $P^{1/4}T^2$. No divisibility of $P$ by $U$ is assumed.

## 2. Reducing coefficients before reducing values

At $m=0$ the distance of $S$ above $\sqrt N$ is $B^2/(S+\sqrt N)\le T^4 U/(2P)<1$. Check the ceiling of $\sqrt N$ by a square test. Suppose $m>0$. Let $D$ be the nearest integer to $U^2/(2P)$ with ties upward. Write
$$
             x=m^2,\qquad z=S-P-Dx,\qquad A=P+Dx+z .
$$
The public polynomial
$$
            G=(P+Dx+z)^2-N-U^2x
$$
is $2mUv+v^2$ at the true point. Divide **each integer coefficient** by $U$, rounding the quotient to the nearest integer with ties upward. Write the resulting identity
$$
 G=UQ+J,\quad Q=a+b x+c x^2+d z,\qquad
 J=r+s x+t x^2+u z+w xz+z^2 .                                   \tag{3}
$$
Each coefficient of $J$ has magnitude at most $U/2$. The $xz$ and $z^2$ terms have zero quotient because $2D\le2U^2/P<U/2$ and $1<U/2$. In particular $w=2D$. This is how one can avoid rounding the hidden value of $G/U$.

There is one additional integer $y=Q(x,z)-2mv$ with
$$
             v^2=J(x,z)+Uy,\qquad
           f=(Q-y)^2-4x(J+Uy)=0.                                  \tag{4}
$$
Here $y$ is a carry caused by the evaluation of several already reduced coefficients. The large integer $v$ has disappeared from the equation.

The following bounds use (1) and (2):
$$
                   x\le T^2,\qquad |z|\le6T^4,\qquad |y|\le8T^4.   \tag{5}
$$
Indeed $R<U/2$ and $B\le2UT$. The error on replacing $S$ by $\sqrt N+B^2/(2\sqrt N)$ is at most $B^4/(8P^3)\le2T^4$. Replacing $B^2$ by $U^2x$ in that linear term costs at most $T^3+T^4 U/(2P)$. Replacing $\sqrt N$ in its denominator by $P$ costs at most $T^2U^2/(2P^2)$, and the two roundings cost at most $1+T^2/2$. This proves the $z$ bound. Finally
$$
 \frac{|J|}{U}\le(1+T^2+T^4+6T^4)/2+12(D/U)T^6+36T^8/U .
$$
Use $D/U\le U/P$, (1), and $v^2/U\le T^4$ to get (5).

## 3. A small lattice and the space of directions

With $r,s,t,u,w$ denoting the coefficients in (3), form the column $h$ and row $c_*$ given by
$$
\begin{aligned}
 h^\top={}&(x^4,x^3,x^2,x,1,z,xz,x^2z,z^2,y,xy,x^2y,zy,y^2-4xz^2),\\
 c_*={}&(c^2,\,2bc-4t,\,b^2+2ac-4s,\,2ab-4r,\,a^2,\,2ad,\\
       &\hspace{7mm}2bd-4u,\,2cd-4w,\,d^2,\,-2a,\,-2b-4U,\,-2c,\,-2d,\,1).
\end{aligned}
$$
Thus $f=c_*h$. Give $x,y,z$ weights $2,4,4$ respectively. The 14 row weights are
$$
                 (8,6,4,2,0,4,6,8,8,4,6,8,8,10),
$$
with sum 82. By (5) each entry of $h$ is bounded by $208 T^{w_i}$ in row $i$ and a partial derivative with respect to a variable of weight $e$ is bounded by $208 T^{w_i-e}$. Negative-weight derivatives vanish.

Use the exact integer kernel of $c_*$ with basis $e_j-(c_*)_j e_{14}$ for $1\le j\le13$. Scale coordinate $i$ by $T^{10-w_i}$. Reduce the basis by [LLL with parameter 3/4](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf). Keep all rows of length at most $2^{17}T^{10}$ and undo the scaling. Let $W$ be their rational span. As in [note 140, section 2](140-tangent-carries.md), the true $h$ lies in $W$. Its scaled length is at most $\sqrt{14}\,208T^{10}<2^{10}T^{10}$. The reduced rows through its last nonzero basis coefficient have lengths at most $2^{13/2}$ times that bound by the Gram–Schmidt argument. Each retained column in a matrix basis for $W$ has entry bounded by $2^{17}T^{w_i}$ in row $i$.

Let $H$ be the Jacobian of $h$ at the hidden point. The public polynomial equations are $g_j=\lambda_j^\top h=0$ for a rational basis $\lambda_j$ of $W^\perp$. A direction $\delta$ satisfies the linearizations precisely when $H\delta\in W$. We will prove
$$
             H\delta\in W\quad\Longrightarrow\quad
                       dA=D\delta_x+\delta_z=0.                   \tag{6}
$$

## 4. Divisibility of the differential

The $y$ column of $H$ is outside $W$, since $f_y=-4mB\ne0$ at the true solution. Write $K=2^{280}$. Two small determinant constructions suffice.

* If $H_y,H_z$ are dependent modulo $W$, express $H_z$ using a basis of $W$ and $H_y$. Clearing a full column minor gives an integer tangent with $\delta_x=0$ and $0<|\delta_z|\le K T^{78}$.
* Otherwise, if $H_x$ is outside the span of those two columns and $W$, (6) holds trivially. If it is in the span, every tangent is a multiple of one integer direction with $0<|\delta_x|\le K T^{74}$ and $|\delta_z|\le K T^{76}$.

For the first construction the selected determinant contains a derivative column of weight four. For the second, the two determinants contain derivative columns of weights four and four, or four and two. Subtract these from the maximum row weight sum 82. Each determinant constant is at most $14!(2^{17})^{14}<K$. This is the same minor argument as in [note 140, section 3](140-tangent-carries.md).

Near $x=m^2>0$ write the function
$$
                   B_*=\sqrt x\,U+(Q-y)/(2\sqrt x).
$$
At the true point this is $B$. There is an exact identity
$$
                  f=-4x\big(A^2-B_*^2-N\big).
$$
Thus a tangent has $S\,dA=B\,dB_*$. At the true point
$$
            2m^2 dB_*=(mU-v)\delta_x+m(dQ-\delta_y)
$$
is integral for an integer tangent. Coprimality gives $\gcd(S,B)=1$, so
$$
                              B\mid 2m^2 dA.                       \tag{7}
$$
Here $B\ge mU/2$. In the first case, $4mKT^{78}<U$ makes $2m^2|dA|<B$, impossible since $dA=\delta_z\ne0$. In the second case it suffices that
$$
                 4K\left(\frac{T^{75}U}{P}+\frac{T^{77}}{U}\right)<1 ,
$$
which follows from (1). Hence $dA=0$ on the generating direction by (7), proving (6). This proof allows $D$ to be small. It never infers that $\delta_x$ or $\delta_z$ separately vanishes.

## 5. A finite list of values without a full-rank test

Here is a useful general fact over the rationals. Given fixed numbers of variables and equations of bounded degree, consider polynomials $g_j$ and a polynomial $A$ of bounded degree. The values of $A$ on the common zeros where every tangent annihilates $dA$ form a finite list over the complex numbers. All possible integer values can be included in a polynomial-time list, allowing extra candidates.

Introduce multipliers $\mu_j$ and the output $s_*$, and use the polynomial system
$$
 g_j=0,\qquad \nabla A=\sum_j\mu_j\nabla g_j,\qquad s_*=A .       \tag{8}
$$
The middle equality is the row-span criterion for annihilating the common tangent kernel. On each irreducible component of this enlarged system over $\mathbb C$, take the field of rational functions. Every derivation over $\mathbb C$ kills $g_j$ and therefore kills $A$ by the chain rule and (8). If $A$ were transcendental over $\mathbb C$, include it in a transcendence basis and differentiate with respect to it. This derivation extends through a finite algebraic extension in characteristic zero by differentiating minimal polynomials, whose derivatives are nonzero at their roots. That would give derivative one, a contradiction. Thus $A$ is constant on each component, and there are finitely many components. The argument also covers singular points.

For computation, eliminate everything except $s_*$ using a lexicographic Gröbner basis. A nonzero eliminant exists because the image is finite. Explicitly a power of the product of the linear factors for its finitely many values lies in the ideal over $\mathbb C$ by the Nullstellensatz. The same elimination computation over $\mathbb Q$ gives a nonzero polynomial since extending the coefficient field preserves a Gröbner basis. See the [elimination theorem](https://math.colorado.edu/~rohi1040/expository/groebner_bases.pdf#page=7). One can reduce the number of multipliers to at most the number of variables by trying independent subsets for the row span, while retaining all $g_j=0$.

For fixed numbers and degrees this takes polynomial bit time. For instance, the Buchberger algorithm with a fixed selection rule has only finitely many possible support patterns at each step. An unbounded tree of such steps would have an infinite branch. Each nonzero new remainder strictly enlarges the leading monomial ideal, which cannot happen infinitely often by the ascending chain condition. Each individual reduction strictly decreases the leading monomial, and finitely many pairs remain after the final enlargement. Thus the arithmetic operation count has a constant bound depending only on the format. Rational bit lengths remain polynomial under that fixed number of operations. Factor the univariate polynomial over $\mathbb Q$ and try its integer roots. Alternatively eliminate over the reals by [fixed-format quantifier elimination](https://www.math.purdue.edu/~sbasu/raag_survey2011_final-sep4-2014.pdf#page=16), using the same finite-image proof.

Apply this result to (6). At least the true $S$ is on the list. Check each candidate by testing $S^2-N$ for a square and verifying the product. No hidden point is needed by the computation. This closes the theorem.

The spacing remains a real restriction. The method can decide a narrow alignment for a grid chosen after seeing the input. It does not guarantee that the true half-gap lies in one of polynomially many such grids.
