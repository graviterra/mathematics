# Differentiation while preserving a modular line

Research derivation • 14 December 2026

An ordinary derivative can lose one full power of the hidden divisor. We can choose a direction depending on the variables which retains every power. The same direction may happen to preserve the curve itself. In that case its eigenvalues give an escape from the symmetry.

## 1. The statement

Let $N>1$ be odd. Put $f=(1,a,c)$, $X=(X_1,X_2,T)^\top$, $F=fX$, $I=(N,F)$ in the integral polynomial ring. Let
$$
 D=\operatorname{diag}(H_1,H_2,1),\quad Z=H_1H_2,\quad
 P=(u,v,1)^\top,\qquad |u|\le H_1,\quad |v|\le H_2
$$
with positive integer radii. Suppose $1<g=\gcd(N,F(P))<N$. Let $C$ be a given primitive integral homogeneous polynomial irreducible over the rationals, of fixed degree $e\ge2$, with $C(P)=0$, $C\in I^t$. Write $B=\|C(DX)\|_\infty$ for its maximum absolute coefficient and $n_e=(e+1)(e+2)/2$.

**Lemma.** For $e\ge3$ a deterministic polynomial-time algorithm using the public data gives a proper split or
$$
                 B\ \ge\ \frac{g^t}{16 e n_e\, N^{1/4}}.          \tag{1}
$$
For $e=2$ one can instead obtain a split or
$$
                 B\ \ge\ \frac{g^t}{2 e n_e}(Z/N)^{1/3}.          \tag{2}
$$
The bounds are implications on an unsuccessful branch, conditional on the point. No knowledge of $P$ or $g$ is needed. Bit complexity includes the size of the supplied form and line. No primality or squarefreeness of $N$ enters the argument.

First intersect the curve with a nonzero first partial derivative. The derivative has lower degree, hence is coprime to $C$. This finds any rational singular point in the affine chart of the required size. Check the original gcd on each candidate. If an irreducible rational curve splits geometrically, its absolute components form a single orbit under conjugation. Every rational point lies on all the conjugates, hence is singular. Characteristic zero ensures the absence of repeated components. We may therefore assume absolute irreducibility on the remaining branch. The algorithm can run the remaining steps without testing this assumption.

## 2. A short matrix

Use integral three-by-three matrices $A$ with $A_{33}=0$ and
$$
                         f A=r f\pmod N,\qquad r=(f A)_1 .
$$
The zero entry chooses representatives modulo scalar matrices. The other two equations have independent pivots $A_{12}, A_{13}$ over every modulus since $f_1=1$. The index in the eight variables is $N^2$. Scale by $A\mapsto D^{-1}AD$. The eight scale factors have product one, as the off-diagonal ones occur in reciprocal pairs. Thus [LLL at parameter $3/4$](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf) gives a nonzero, necessarily nonscalar $A$ with Frobenius norm after scaling
$$
                 M=\|D^{-1}AD\|_F\le 2^{7/4}N^{1/4}.              \tag{3}
$$
Clear the denominators for reduction and then restore the scale.

Define the derivation $\delta_A C=\nabla C(X)\cdot AX$. It kills $N$ and sends $F$ to $r F+N L$ with $L$ integral linear. The product rule shows that $\delta_A$ preserves $I^t$ for every $t$. Thus
$$
 g^t\mid \delta_A C(P),\qquad
 |\delta_A C(P)|\le \sqrt{3}\,e n_e B M.
$$
For the estimate evaluate in the scaled variables at $D^{-1}P$. Each component of the scaled displacement has magnitude at most $\sqrt3 M$, and the sum of the partial derivative bounds is $e n_e B$.

If (1) fails, this derivative vanishes as an integer. Whenever it is not a scalar multiple of $C$, the two forms are coprime by degree. Intersect in the affine chart and test the gcd. We can try the intersection regardless of whether (1) fails.

## 3. When the matrix preserves the curve

**Claim.** Suppose a rational nonscalar matrix satisfies $\delta_A C=\lambda C$ for an absolutely irreducible ternary form of degree at least three. All eigenvalues of $A$ are rational.

If an eigenvalue is repeated, conjugacy preserves multiplicity. A cubic characteristic polynomial therefore forces that root and the remaining root to be rational. Otherwise diagonalize over an algebraic closure. Every supported monomial of $C$ in the new coordinates has the same additive weight, the dot product of its exponent vector with the eigenvalues. There are at least two monomials by absolute irreducibility. Subtracting their exponents gives an integral nonzero relation on the eigenvalues, with sum of coefficients zero. Since the three roots are distinct, they can be written
$$
                       \alpha+\beta z_i,\qquad z_i\in\mathbb Q,
                       \quad\beta\ne0
$$
by expressing the third root in terms of the first two.

Any Galois permutation acts on the three $z_i$ by an affine map with rational coefficients, determined by the images of two distinct rational numbers. An increasing permutation of a finite ordered set is the identity. A decreasing one must exchange the extremes and fix the middle. This forces the three numbers to be an arithmetic progression. In that case, ordered by $z_i$, differences between supported exponents are multiples of $(1,-2,1)$. Remove the common monomial factor and take the two extreme exponents. The remaining form is homogeneous in $X_1X_3$ and $X_2^2$ in eigenvector coordinates. Over the algebraic closure it factors into quadratics. With degree at least three either a monomial was removed or there is more than one factor. Both contradict absolute irreducibility. Hence every Galois permutation is trivial. This proves the claim, including $\lambda=0$.

For our integral matrix the rational eigenvalues $\rho$ are integers. Compute them by rational factorization of the characteristic polynomial. From $f(A-r\,\mathrm{Id})=0\bmod N$, multiplication by the adjugate and $f_1=1$ give $N\mid\det(A-r\,\mathrm{Id})$. Test $\gcd(N,r-\rho)$ for each root. At least one is greater than one. Either we have a proper divisor, or some root satisfies $r=\rho\bmod N$.

Take any nonzero column $W$ of $A-\rho\,\mathrm{Id}$. Then $fW=0\bmod N$ and
$$
                        \|D^{-1}W\|_2\le 2M .
$$
Indeed $|\rho|\le M$ by similarity and the spectral radius bound, and the column is obtained from the corresponding scaled column by dividing by a diagonal entry of $D$ of size at least one. Now the constant derivation $\partial_W$ preserves every $I^t$ too. Its value at $P$ has magnitude at most $2 e n_e B M$ and vanishes if (1) fails. The derivative is nonzero as a polynomial. Otherwise, after an invertible linear change of coordinates, $C$ would be a binary form, which splits over the algebraic closure in degree at least two. The degree has dropped, so we have the coprime intersection. This finishes (1).

## 4. The conic variant

Use the rank-three lattice of integral $W$ with $fW=0\bmod N$, scaled by $D^{-1}$. Its determinant is $N/Z$. LLL gives a nonzero such vector of scaled length at most $\sqrt2(N/Z)^{1/3}$. Apply the constant derivative directly. The same nonvanishing argument after removing singular rational points proves (2). The matrix argument in section 3 would allow an irreducible quadratic, explaining the separate treatment.

## 5. What was tested

In [twelve tests](line-directions.csv) we deliberately constructed irreducible sextics of order two at the modular line and passing through a chosen integer point. The ordinary first partial failed the sufficient one-power norm test on all twelve. The matrix derivative retained order at least two and passed the two-power norm test in every case. Its intersection with the sextic recovered the designated divisor in all twelve. The inputs had 191 to 1,023 bits. The two norm tests compare sufficient inequalities. Failure of one inequality alone says nothing about whether the derivative at a particular point might vanish.

In [fifteen symmetry controls](line-symmetry.csv) the chosen matrix kills the curve identically. Every selected column gave a nonzero coprime derivative. These controls check the algebra of the exceptional case, with no small-point or factor recovery claim. The [replay guide](REPLAY.md) gives the exact constructions.

The gain in [note 155](155-growing-projection.md) comes from using (1) at both orders one and two. The lemma assumes a supplied curve and a point promise. It gives no algorithm for generating that promise from an arbitrary integer.
