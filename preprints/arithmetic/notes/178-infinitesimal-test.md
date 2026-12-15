# A local rationality test from a first derivative

Research derivation • 14 December 2026

A zero of an elliptic division polynomial can have two causes. A point may have order divisible by the characteristic, or it may be killed entirely by the other part of the multiplier. Moving the curve to first order distinguishes these cases. More importantly, the resulting tangent **identifies** the points of order equal to the characteristic, up to sign if we square it. This lets us test whole sets of labels for rationality. [Note 179](179-trace-sidon.md) uses the test to give a deterministic polynomial bound for a family with a completely unrestricted cofactor.

This argument grew out of a joint search. The arithmetic collaborator proposed the trace-one family and a paired choice of coordinates. A difficulty with a point killed in two characteristics led to the derivative test. The collaborator then proposed comparing the squared tangents on conjugate labels. The formal group and orbit arguments below spell out the necessary qualifications.

## 1. Context and hypotheses

[Qi Cheng, *A New Class of Unsafe Primes*](https://eprint.iacr.org/2002/109.pdf) uses multiplication by the input integer on a curve with a local group of order $p$, evaluating the division polynomial at a random coordinate. [Sedláček and collaborators, *I Want to Break Square-free*](https://crocs.fi.muni.cz/_media/publications/pdf/2019-secrypt-sedlacek.pdf) analyze and simplify the randomized choice. Their Algorithm 1 samples coordinates. [Belding, section 7](https://arxiv.org/pdf/math/0703906#page=13) uses nonconstant lifts to dual numbers and multiplication by the characteristic on anomalous curves. The individual ingredients have substantial precedent. The proposed application here combines a public multiplier, a collision test in an auxiliary algebra and a counting argument on other torsion. No priority claim is made.

Fix an odd composite integer $N$ and an unknown prime $p\mid N$ larger than 3. Use a public smooth short Weierstrass model
$$
 E:\quad y^2=f(x)=x^3+Ax+B,\qquad p\nmid AB(4A^3+27B^2).
$$
Assume the trace $a_p=p+1-\#E(\mathbb F_p)$ is $1$ or $-1$. No other prime in $N$ needs this property. Test the displayed constants by gcd first. In the intended application all fixed exceptional primes can also be tried directly. All finite fields in the proof sit inside the algebraic closure of $\mathbb F_p$.

First suppose $p\parallel N$. For a geometric point $P$ killed by $N$, lift it to the curve with $B$ replaced by $B+\epsilon$ over the dual numbers, $\epsilon^2=0$. Write
$$
 z([N]\widetilde P)=\epsilon D_N(P),\qquad z=-x/y
$$
in the formal parameter at the origin. Lifts exist by smoothness. The kernel of reduction is the additive tangent line, where $[N]$ acts by zero. This proves independence of the lift and additivity of $D_N$. It kills every prime-to-$p$ point of the kernel.

**Lemma.** $D_N$ is injective on the geometric $p$-torsion. Its square on the whole geometric $N$-torsion belongs to $\mathbb F_p$.

Indeed a nonzero point $P$ of order $p$ cannot lift to a section killed by $p$. Here is a proof of this sometimes important nonvanishing condition. For the deformed curve $\mathcal E$, relative Frobenius $F$ lands in a constant curve $\mathcal E^{(p)}$, since the $p$th power kills $\epsilon$. Its dual $V$ has degree $p$ and $VF=[p]$. If a lift were killed by $p$, then $V$ would kill the constant section $F(\widetilde P)$, which reduces to a point of order $p$. The $p$ disjoint multiples exhaust its finite flat kernel of rank $p$. The quotient of the constant curve by this constant subgroup is constant by base change. This would make $\mathcal E$ constant. But the derivative in $B$ of $1728\cdot4A^3/(4A^3+27B^2)$ is a unit. For the group-scheme facts see [*Elliptic curves and their moduli spaces*, sections on isogenies and §15](https://amihatsch.github.io/ref/EC.pdf#page=88). Multiplication by $N/p$ is invertible on the tangent, proving injectivity.

Frobenius $\sigma$ is invertible on geometric points. By its characteristic equation $\sigma^2-a_p\sigma+p=0$, it acts by $a_p=\pm1$ on geometric $p$-torsion. The construction of $D_N$ commutes with $\sigma$. The prime-to-$p$ part contributes zero, so $D_N(P)^p=a_p D_N(P)$. This proves the square assertion, including mixed-order points. For **two points of order $p$**, equality of squares holds precisely for equal $x$ coordinates, by injectivity up to sign. On all other points of the kernel only the forward implication from conjugacy to equality of squares will be used.

## 2. Computing without knowing the characteristic

Use the usual affine division polynomials $\psi_n,\phi_n,\omega_n$. For odd $n$ the first two depend on $x,A,B$ alone. The coordinates of $[n]P$ are
$$
                   (\phi_n\psi_n:\omega_n:\psi_n^3).
$$
The formula holds over rings at smooth affine inputs, by [Jin, *Homogeneous division polynomials for Weierstrass elliptic curves*](https://arxiv.org/pdf/1303.4327). In the field at a zero of $\psi_N$, the second coordinate is nonzero and $\omega_N^2=\phi_N^3$ there. For $f(x)\ne0$ keep $x$ fixed and lift $y$ by adding $\epsilon/(2y)$. Consequently
$$
 \boxed{\quad \psi_N(x)=0,\qquad
       D_N(P)^2=\frac{(\partial_B\psi_N(x))^2}{\phi_N(x)} .\quad}       \tag{1}
$$
Here and below the derivative holds $x$ fixed, including when $x$ was originally constructed using $B$. The denominator is a unit on this zero locus. This is evaluation of a logarithmic-depth recurrence with boundedly many neighboring indices at each halving. The standard recurrences and finite checks are in [the replay guide](REPLAY.md). Only ring operations on numbers of polynomial bit length are required. The degree of the formal polynomial in $x$ can be enormous.

**Repeated factor.** Let $p^a\parallel N$ with $a\ge2$. Suppose $x$ reduces to the coordinate of a point of exact order $p$. Then the derivative in (1), evaluated at any integral lift with that reduction in an unramified extension, has valuation exactly $a-1$. In particular the rank test below splits $N$.

To verify the claim lift $x$ and choose $y$ over unramified integers, adjoining a residue extension as necessary. The value $f(x)$ is a unit. Over their dual numbers write $z([p]\widetilde P)=z_0+\epsilon z_1$. We have $z_0\in pR$ and $z_1$ a unit by the preceding proof with multiplier $p$. Set $m=N/p$. For the formal group law depending on $B$,
$$
 z([N]\widetilde P)=[m]_B(z_0)+\epsilon
       \big([m]'_B(z_0)z_1+(\partial_B[m]_B)(z_0)\big).
$$
The first term is in $p^aR$, by iterating $[p]\,(z)=pz+O(z^2)$. To check the parameter derivative, use $[m]\,(z)=L^{-1}(mL(z))$ for the formal logarithm $L$, the integral of the normalized invariant differential. Both $L(z)$ and $\partial_B L(z)$ take values in $pR$ for $z\in pR$ since the degree-$i$ coefficient has denominator at worst $i$. Differentiating $L([m]\,(z))=mL(z)$ at fixed $z_0$ shows $(\partial_B[m])(z_0)\in p^aR$. The series $L'$ has unit value on $pR$, hence $[m]'(z_0)=m L'(z_0)/L'([m]\,(z_0))$ has valuation $a-1$. Equivalently the calculation with $L$ follows by integrating the invariant-differential identity for $[m]$ in characteristic zero. In the chart $z=-\phi_N\psi_N/\omega_N$ the prefactor is a unit and $\psi_N$ vanishes modulo $p^a$. The valuation therefore transfers to $\partial_B\psi_N$. This extra parameter term matters when varying the curve.

## 3. Forcing the correct twist

Suppose a nonzero nonsquare $t_0$ at $p$ is available in a split auxiliary algebra, possibly with different nonsquare values on its components. [Note 179](179-trace-sidon.md) constructs it without knowing $p$ on the stated families. For $t=t_0 w^2$ with $w\ne0$ in $\mathbb F_p$ and $t\ne-1$, put
$$
             x_0(t)=-\frac{B(t^2+t+1)}{A t(t+1)},\qquad
             x_1(t)=t x_0(t).
$$
Then $f(x_1)=t^3 f(x_0)$ by subtraction. Neither value vanishes, since the base curve has odd order and a root of $f$ would give rational two-torsion. The two coordinates give opposite square characters. One therefore represents a nonzero point of order exactly $p$, the other a point of order dividing $p+2$. Indeed the rational and anti-rational subgroups for Frobenius have orders $p+1-a_p$ and $p+1+a_p$ by quadratic twisting. This proves existence without choosing a sign of $a_p$.

Call a coordinate successful when $f(x)\ne0$, $\psi_N(x)=0$, $\partial_B\psi_N(x)\ne0$, and $\phi_N(x)\ne0$. If $p\parallel N$, exactly one of the two coordinates succeeds, even when $N$ also kills the other point. If $p^2\mid N$, first apply the construction to a singleton with $w=1,2$ to avoid the forbidden values. In a good component the derivative is a nonzero nonunit modulo $p^a$, forcing a split. Thus we may use the simple-prime argument for the rest of the correct run.

## 4. Detecting whether all labels are rational

Work over a fixed base component rational at $p$, with $t_0$ nonsquare there. Let a finite étale algebra of rank $n$ describe a set of $n$ geometric labels permuted by Frobenius. Suppose **either all are fixed or none are fixed**. This promise will hold on the fibers where the answer is needed. Choose a basis $e_0,\ldots,e_{n-1}$ of the algebra. Try
$$
 \alpha=\sum_{j=0}^{n-1}c^j e_j,\qquad
 t=t_0(k+\alpha)^2 .
$$
Require $\alpha$ to separate the labels, all denominators and both $f$ values to be nonzero, and separately in each of the two slots $i=0,1$ require $x_i(t)$ to separate the labels. Require at least one success per label. Within each slot require the values (1) on successful labels to be pairwise distinct. Accept if some trial passes.

If all labels are fixed, choose $c$ giving distinct evaluations. At most $(n-1)\binom n2$ choices fail, because evaluations differ on a basis. With these evaluations fixed, at most $3n$ choices of $k$ give $t=0,-1$. For each pair of distinct evaluations, equality in the first slot requires
$$
 (t_i-t_j)(t_i+t_j+1)=0,
$$
and in the second requires
$$
 (t_i-t_j)((t_i+1)(t_j+1)-1)=0.
$$
These are nonzero polynomials in $k$ of degrees at most three and five. Thus trying $c$ from zero through $(n-1)\binom n2$ and $k$ from zero through $3n+8\binom n2$ suffices when $p$ exceeds the bounds. The paired choice ensures one success per label, and injectivity on $p$-torsion ensures distinct squares in each slot.

If no labels are fixed, a successful label has a different Frobenius conjugate. The same slot succeeds on the conjugate, with exactly the same square by section 1. Hence no trial passes. This proof does not assume that the point above a nonrational label has order $p$ or even that its order is coprime to $p$. It also explains why testing the derivative alone would be insufficient.

## 5. How a test over hidden fields becomes public

All the preceding tests can be implemented on finite free algebras over $\mathbb Z/N$, without decomposing $N$. Here are details to specify the computational model.

* For a matrix over $\mathbb Z/N$, look for a nonzero entry. Its gcd with $N$ either splits the input or gives an invertible pivot. Row and column reduction then gives an identity block and a zero block, or a split. On the no-split branch the rank, kernel and image descriptions specialize correctly to every prime. In particular a component with a scalar divisible by $p$ but nonzero modulo $p^a$ in an unramified product cannot end with just identity and zero blocks for its multiplication matrix. Its cokernel has a nonfree summand over $\mathbb Z/p^a$.
* In finite étale algebras, split a scalar into its zero and invertible components by reducing its multiplication matrix. In a product of unramified local rings, once nonzero nonunits have been excluded, the image and kernel are complementary ideals. Decompose 1 in this direct sum by linear algebra to get the two idempotents. Addition, multiplication and complementation of Boolean subsets can now be done with idempotents. For a matrix over this algebra refine the base by these idempotents when pivot behavior differs. On each component use the available pivot or the zero block. Ranks of disjoint pieces sum to at most the original rank, so this does not require enumeration of joint truth assignments.
* For a test over a fiber, the condition that some label passes is the positive rank of the passing idempotent over its base. Pairwise tests use the tensor square over the base. The diagonal can be identified by equality of every basis evaluation, or by a separating element once its separation is verified. One can verify separation itself by the discriminant of the characteristic polynomial of multiplication. After quantifying over a fiber keep its Boolean answer on the base. Finite unions over $c,k$ are taken on that base. This implements the test independently on every base component.
* In the torsion construction of note 179, bases can be chosen over each current component by reduction. If a base is refined only for computational purposes, ranks are added back over the original base before any orbit count. Over a rational geometric base point, every operation is defined over its field. In particular the accepted subset is Frobenius invariant, including on fibers where the all-or-none promise is absent.

Polynomial ranks, polynomially many trials, a fixed number of nested tensor products and linear algebra over the input ring give polynomial bit complexity. Any proposed proper divisor is checked directly. Trials with incorrect auxiliary guesses may be abandoned on a failed precondition. The proof requires only the projections at the one promised prime on a correct run.

## 6. A tie on a concrete example

For $N=1213\cdot16981$ take $A=-264,B=-1694$ and $x=15$. Both local points are killed. The ordinary division polynomial gives zero modulo $N$. Direct differentiation gives $\partial_B\psi_N=14247059\bmod N$ with gcd $16981$. This is a case where the first derivative separates an actual tie. The [saved checks](tangent-ties.csv) and [replay guide](REPLAY.md) include independent group-order checks. This example only tests the derivative step. The universal quantifiers for the promised family come from the proofs.

**A collision that the derivative alone misses.** Keep the same curve over $p=1213$, with $u^2=5$ in the quadratic extension. Put $P=(2,453)$, $R=(0,157u)$ and use $N=1213\cdot1215$. The points $P+R$ and $P-R$ have conjugate coordinates $234\pm223u$. Both pass the zero and nonzero derivative conditions. Formula (1) gives 1120 at both, also 1120 at $P$, and zero at $R$. Here $P$ has order $p$ and $R$ belongs to the group of order $p+2$. Their sums are mixed-order points. A rule accepting every successful label without the distinctness test could therefore accept a moving pair. This example specifically tests the reason for the collision condition.
