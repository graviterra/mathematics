# An explicit bound for two unknown coordinates

Research derivation • 14 December 2026

[Note 147](147-quotient-cuts.md) gives an existence theorem for any fixed dimension. In two variables a direct calculation gives a numerical bound with small lattice dimensions. Two cubic equations may share a conic. We prove how to handle that case without a generic independence hypothesis.

## 1. Statement

Let $N$ be odd. Suppose an integer affine polynomial $F(X,Y)$ is given. For some unknown integers $|x|\le H_1$, $|y|\le H_2$ put $g=\gcd(N,F(x,y))$. Write $Z=H_1 H_2$, $h=\min(H_1,H_2)$ with both bounds positive integers. Assume
$$
        \sqrt{N/2}\le g<N,\qquad
          \boxed{\quad 2^{120} Z^{20}\le N h^6.\quad}             \tag{1}
$$
Then one can find a proper divisor of $N$ deterministically in polynomial time. With equal bounds $H$ this permits $H^{34}\le N/2^{120}$. More generally, for any fixed $K$ the condition $Z\le b^K N^{1/20}$ suffices by subdividing the box into polynomially many translated smaller ones. To do so, divide the longer side into $O(2^8 b^K)$ parts, using singletons if necessary. At sufficiently large $N$ the product of the two new radii, each at least one, can be made at most $N^{1/20}/64$ unless a coordinate is fixed, when the univariate case suffices. Small $N$ may be handled separately. The input coefficients may be much larger than the hidden divisor.

Two unknown binary blocks of a factor are a special case, with $F$ equal to the known portion plus the two appropriately shifted variables. This also handles an arbitrary affine value divisible by a large proper divisor without a corresponding representation of its cofactor. The proof makes a much smaller allowance for the total number of unknown bits than the heuristic estimates of [Herrmann and May](https://www.iacr.org/archive/asiacrypt2008/53500412/53500412.pdf#page=5).

## 2. Either a quadratic or two independent cubics

Test each nonconstant coefficient of $F$ by gcd with $N$. Take a proper factor immediately. If both coefficients are zero modulo $N$, use the constant term. Otherwise normalize a unit coefficient, say that of $X$, to one modulo $N$.

Consider integer polynomials of total degree at most three whose reduction modulo $N$ is a multiple of the normalized affine form by a polynomial of degree at most two. Multiplication by the form is injective, even modulo a composite, by the monic leading term in $X$. The index is $N^{10-6}=N^4$. A basis consists of the six products by monomials through degree two and $N$ times $1,Y,Y^2,Y^3$. Scale the column for $X^aY^d$ by $H_1^a H_2^d$. The determinant becomes
$$
                              L=N^4 Z^{10}.
$$

Apply [LLL with parameter $3/4$](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf). With scaled rows $v_i$ and Gram–Schmidt lengths $s_i$, $\|v_1\|\le2^{9/4}L^{1/10}$. Also $s_{i+1}\ge s_i/\sqrt2$, so $s_2\le 4(L/s_1)^{1/9}$ by multiplying the final nine lengths. Size reduction gives $\|v_2\|\le\sqrt{3/2}\,s_2$. Each scaled 1-norm bounds the absolute value of the corresponding polynomial at the hidden point.

The first 1-norm is below $\sqrt{N/2}$ by (1), since $N\ge2^{120}Z^{17}$ follows from $h^2\le Z$. Every lattice polynomial evaluates to a multiple of $g$, so the first must vanish. If it has degree at most two, proceed to section 3. Otherwise $s_1\ge h^3$. Thus
$$
            \|v_2\|_1\le4\sqrt{15}\,(N^4 Z^{10}/h^3)^{1/9}
                             <\sqrt{N/2}
$$
by (1). The second polynomial vanishes too, and is linearly independent of the first.

The common polynomial gcd of two independent cubics has degree at most two. Divide it out and solve the coprime residual pair for the isolated points. Check the gcd's own components separately. This covers all solutions, including intersections between components. Coprime bivariate equations of bounded degree can be solved by a univariate resultant followed by substitution and rational-root testing. A common vertical line would contradict coprimality. Constants and polynomials in one variable can be handled directly. All returned points are checked by a gcd with the original $F$.

## 3. Lines and singular conics

For a linear equation use the integral parameterization of its solutions by extended gcd. Intersect with the box. The free integer parameter lies in an interval of length at most $2\max(H_1,H_2)$ since some step is a nonzero integer. Substitution in $F$ gives a linear polynomial. A proper gcd of the slope with $N$ wins immediately. For a zero slope modulo $N$ check the constant, and for a unit normalize to monic. The [univariate small-divisor calculation](08-two-intervals-and-small-roots.md) at $\beta=1/2$ handles this range since $Z\le N^{1/17}$.

Split reducible quadratics over the rationals. For a quadratic homogenized with a third variable, form the symmetric integer matrix of twice the form, with doubled diagonal coefficients. If the matrix is singular and the conic is irreducible over the rationals, every rational point is singular. Indeed it splits into conjugate lines over the algebraic closure, and a rational point on one must also lie on the other. The singular equations are linear. All polynomial degrees here are fixed. For instance rational linear factors of a conic can also be found by rational diagonalization and testing a rational square.

## 4. A nonsingular irreducible conic

Write its primitive equation as $C$, with row of six coefficients in the monomials through degree two. Denote their weights by $w_i=H_1^a H_2^d$ as before, so $\prod_i w_i=Z^4$. Find the rank-five integral kernel of the row, scale column $i$ by $Z^2/w_i$, reduce by LLL, and retain the rows of length at most $16Z^2$. Undo scaling. At a hidden point on the conic the evaluation vector has scaled norm at most $\sqrt6 Z^2$, so is in the retained span by the last-index argument in [note 147](147-quotient-cuts.md). If the rank is below five, an independent quadratic or lower equation follows by taking the annihilator. It is coprime to $C$ by irreducibility. Solve by the preceding resultant method. A branch with no possible point can be discarded.

If the rank is five the signed maximal minors give a nonzero multiple of the primitive coefficient vector. Hence
$$
           \|C\|_\infty\le5!\,16^5 Z^4<2^{27}Z^4 .
$$
The determinant of the doubled symmetric matrix is nonzero with absolute value at most $48(2^{27}Z^4)^3<2^{87} Z^{12}<N$. Test this determinant by gcd. Without a split the conic is nonsingular at every prime of $N$. Choose a coefficient of $C$ that is a unit modulo $N$, after individual gcd checks. Primitivity assures one exists if no proper gcd has appeared.

Project quadratics modulo $N$ onto the five other monomials by eliminating this one using $C$. The three products $F,XF,YF$ are independent after projection at every prime of $N$. Otherwise some nonzero affine factor times $F$ is a scalar multiple of $C$ there. A zero multiple is impossible in a polynomial domain. A nonzero multiple would make the homogeneous conic a product of two linear forms, contradicting nonsingularity in odd characteristic.

The preimage lattice of their span modulo $N$ now has dimension five and determinant $N^2$. Scale the five monomials as before. Its determinant is at most $N^2 Z^4$. The first LLL row has scaled 1-norm at most
$$
                          2\sqrt5 (N^2 Z^4)^{1/5}<\sqrt{N/2}.
$$
It must vanish at our point, where projection preserved divisibility by $g$. The eliminated monomial is absent, so the new polynomial is independent of $C$. Solve the coprime pair. This closes the proof even when the two initial cubics have an entire curve of common zeros.

## 5. Tests of the mechanisms

[Twenty generated inputs](blocks-cubics.csv) used two missing binary blocks or an affine congruence at a constructed divisor. Twelve met (1). The first two cubic rows recovered the intended divisor in all twelve. The largest product had 1,536 bits, with coordinate bounds $2^{32},2^{36}$. Six of eight outside the bound were also recovered by trying pairs among the first six rows. Two misses are retained. The generated factors passed probable-prime checks. Gcd and product verification are exact. The short experiment used only the isolated-point branch. All twenty inputs were constructed with information about a factor in the affine form. They are separate from the blind tests.

The [shared-curve controls](blocks-curves.csv) deliberately supplied pairs of equations having a common conic, to exercise section 4 separately. In six high-coefficient cases the retained rank dropped to one. In six parabola cases the retained rank was five and the new projected relation gave the correct point. All twelve gave verified splits. These were constructed inputs to that stage, with no claim that the first two reduced cubic rows ordinarily produce such curves.

The finite reductions used a proved-mode numerical library and explicit norm checks as described in [the replay guide](REPLAY.md). The proof above is independent of their outcomes. There is no inference of a general splitting procedure without the representation in (1).

## 6. Improvement using quartics

The review suggested measuring the volume of the short rows if they share a cubic. This permits the stronger numerical hypothesis
$$
             \boxed{\quad 2^{120}Z^{19}\le N h^9.\quad}        \tag{2}
$$
In particular $2^{120}H^{29}\le N$ suffices at equal radii. For every fixed $K$ one may allow $Z\le b^K N^{1/19}$ by subdividing as in section 1, using a target product at most $N^{1/19}/128$ and enough parts, for example $2^{10} b^K$ on the longer side. If a variable is fixed, invoke the univariate bound directly. Throughout the proof keep the same lower bound $\sqrt{N/2}$ on the proper gcd.

Use the degree-four version of the first lattice. There are 15 monomials, ten products of $F$ with monomials through degree three, and five other generators $NY^k$, $0\le k\le4$. The scaled determinant is $L=N^5 Z^{20}$. With the notation of section 2 and $V_a=\prod_{j\le a}s_j$, $V_0=1$, for $1\le i\le4$ we have
$$
 \begin{aligned}
 s_i&\le 2^{(15-i)/4}(L/V_{i-1})^{1/(16-i)},\\
 \|v_i\|_1&\le \sqrt{15}\,2^{(i-1)/2}s_i
                 <2^7(L/V_{i-1})^{1/(16-i)}.
 \end{aligned}
$$
The first inequality follows by multiplying the remaining Gram–Schmidt bounds. For the second use the size-reduced expansion in orthogonal vectors and $s_j^2\le2^{i-j}s_i^2$ for $j<i$. Every $V_a$ is at least one, by nonzero integral minors of the scaled rows. As $N\ge2^{120}Z^{29/2}$, we have $N^{3/2}>2^{98} Z^{20}$. Even the third row is short enough, since $2^7 L^{1/13}<\sqrt{N/2}$. The first three polynomials vanish.

Their common polynomial gcd has degree at most three by independence. If it has degree three, call its primitive integral representative $C$. The three rows before scaling are $C$ times three independent integral affine polynomials by Gauss's lemma. Take columns corresponding to the leading monomial $m$ of $C$ in graded monomial order, $Xm$ and $Ym$. For $C,XC,YC$ the minor before scaling is triangular, with diagonal the leading coefficient. Passing to the three actual polynomials multiplies its absolute value by a positive integer. The column weights multiply to at least $h^9 Z$. Hence
$$
            V_3\ge h^9 Z,\qquad
            \|v_4\|_1 < 2^7(N^5 Z^{19}/h^9)^{1/12}<\sqrt{N/2}.
$$
Thus a fourth independent equation vanishes. Four independent quartics cannot all be divisible by a cubic, since its affine multiples have dimension three.

In either case solve the common divisor of degree at most two by sections 3 and 4. Their size requirements still hold since $Z\le N^{2/29}$, $2^{87}Z^{12}<N$, and $2\sqrt5(N^2Z^4)^{1/5}<\sqrt{N/2}$. For the residual equations $R_1,\ldots,R_s$ with collective gcd one, a nonzero constant rules out residual solutions. Otherwise choose $t$ from $0,\ldots,8$ so that $R_1$ is coprime to $R_2+tR_3+t^2R_4$, taking a missing $R_4$ as zero. Each of at most four irreducible factors of $R_1$ excludes at most two choices by reduction modulo that factor. Solve this pair and verify all candidates. This proves (2).

In the [quartic experiment](blocks-quartics.csv) all 14 generated systems met (2) and only two met (1). Each first pair already had gcd one, a sufficient norm bound, and a verified divisor at an integer solution. The largest product had 1,536 bits and the two exponents of the bounds were 44 and 48. These cases test the gain in the numerical hypothesis. They do not test a shared cubic, for which the proof uses the minor estimate. The [replay guide](REPLAY.md) records the change of reduction mode after a library failure.
