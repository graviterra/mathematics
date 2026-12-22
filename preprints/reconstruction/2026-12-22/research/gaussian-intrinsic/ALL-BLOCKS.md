# All the original block shears admit an arithmetic algebraic closure

**Graviterra · Gaussian flags and reconstruction · Written theorem**

Write $\mathcal H$ for the full arithmetic rank table on the original function space, $D$ for its generated Gaussian diagram, $K=\mathbb Q_2$ and $k$ for the relative algebraic closure of the countable recovered field $B$ in $K$. Use the all-slot shear $U$ and the full family $(V_\omega)_{\omega\in\{0,1\}^{\mathbb N}}$ of the [original construction](../gaussian-shear-rank/README.md#6-simultaneous-extension-to-many-independent-scalars). At depth $N$ these use $N$ disjoint blocks of $N$ slots each out of $m=2N^4$. A block variable at any depth is chosen by a binary prefix.

**Theorem.** Inside the graph algebra of $\mathcal H$ there is an algebraically closed field $E$ algebraic over
$$
                       k(U,(V_\omega)_\omega)
$$
containing all these **prescribed operators**. Its nonzero elements preserve every label of $D$ setwise on tuples and commute with all the frame permutations. The multiplication map $E\otimes_k K\to\operatorname{End}_{\mathbb Q}(W)$ with ordinary arithmetic multiplication is injective with all nonzero images invertible in the arithmetic graph algebra.

In particular the field actions of [SYMMETRY](SYMMETRY.md) with their entire prescribed lists may all be taken inside the original arithmetic graph algebra. The implementation of permutations on vectors is still by the lifting theorem. Permutations exchanging an ordinary scalar with a shear cannot preserve $\mathcal H$.

We use the finite extension method of [ARITHMETIC-LIFT §§2–4](ARITHMETIC-LIFT.md). The new steps are an integral conjugation preserving the block shears while reducing the all-slot shear to a single extra block, simultaneous diagonalization up to vanishing normalized rank with controlled denominators, and coordinatewise selection of algebraic roots. All changes of basis recover the original operators on conjugating back.

## 1. Two elementary estimates on stages

Work first on one frame component over $\mathbb Z_2$, reducing matrices modulo $2^N$ at the end. If two integral matrices have rational difference of rank fraction $\delta$ over $\mathbb Q_2$, their normalized log image difference rank at depth $N$ is at most $\delta$, by elementary divisors. A matrix and inverse with denominators bounded in valuation by $o(N)$ give inverse operators in the arithmetic graph algebra, by clearing central units as in [ARITHMETIC §2](ARITHMETIC.md#2-scalar-sequences-and-arbitrary-graphs). In particular a rational rank fraction $o(1)$ error is harmless after such clearing.

**Small sets of slots.** An arbitrary integral matrix acting on $b=o(m)$ slots and as the identity on the remaining tensor factors preserves all old cuts by inclusion in the limit. For a fixed centered score, deleting the contribution of those slots changes its normalized value by a random variable of variance $O_w(b/m)$ in the adapted monomial basis. Thus the original cut has vanishing rank distance from the product of the full omitted factor and the cut computed on the remaining slots, retaining the original normalization. Indeed outside an arbitrarily narrow boundary strip only a deviation larger than the strip width can change membership. Chebyshev's inequality and the [strip estimate](../gaussian-shear-rank/README.md#1-the-two-scales) give the assertion for nonconstant scores. Constant scores are immediate. The matrix preserves the product cut, so it preserves the limiting cut by inclusion. This passes to all old labels by the rational operations and rank continuity, and applies after dividing by central units too. If the inverse also satisfies the hypothesis there is equality on every label.

**Chains on a block.** On a block of $b$ slots the one-slot decomposition into four trivial lines and two shear planes, followed by the integral square-free substitution of [the shear computation §§2–3](../gaussian-shear-rank/README.md#2-exact-finite-distance), writes the block shear as $1+2L$. On a summand with $s$ active planes, $L$ is multiplication by the sum of $s$ square-zero commuting variables. In particular $L^j/j!$ is integral. In integral bases we may, at the cost of changing rational rank fraction $O(b^{-1/2})$, replace $L$ by a direct sum of matrices
$$
                 D_\ell:\ e_i\longmapsto i e_{i-1}
                  \quad(0\le i<\ell),\qquad \text{or }D_\ell^t,
                                                              \tag{1}
$$
where $D_\ell e_0=0$. The number of chains divided by the total dimension is $O(b^{-1/2})$.

For detail, omit the map across the middle from degree $\lfloor s/2\rfloor$ to the next degree. In degrees up to that middle use the cited integral admissible-set bases $[A]_t$. Multiplication sends $[A]_t$ to $(t+1-|A|)[A]_{t+1}$ before the endpoint, giving the transpose chains. In the other degrees use the dual bases on complementary sets, giving derivative chains by transposition. The number of chains on this summand is at most $2\binom{s}{\lfloor s/2\rfloor}$ and the omitted rank is at most the same. Under dimension weighting $s$ has law $\mathrm{Bin}(b,1/2)$. The central binomial bound on $s\ge b/4$ and Chebyshev on the remaining tail give the asserted estimates.

## 2. Conjugating the all-slot shear onto a single spare block

Choose a block $R$ of $N$ slots disjoint from the $N^2$ original variable slots, and let $X$ be **all** slots outside $R$. Write
$$
             \beta=U_X,\qquad A_X=(\beta-1)/2,\qquad
             U= \beta U_R
$$
at the stage. Here $A_X$ is integral and nilpotent, and every $A_X^j/j!$ is integral by Section 1. These matrices commute with every individual block shear. We construct an integral invertible matrix $F$ on $X,R$ which commutes with all the individual block shears and satisfies
$$
                        U_R F = F\beta U_R                         \tag{2}
$$
up to rational rank fraction $O(N^{-1/2})$. It then sends the full shear by conjugation to $U_R$ in the arithmetic table.

Replace the operator on $R$ by $1+2D_\ell$ and its transposed versions using the chains of Section 1. On a derivative chain identify $e_i$ with $z^i$ and $D_\ell$ with differentiation on polynomials of degree below $\ell$. Use
$$
                  Ff(z)=\exp(zA_X)\, f(\beta z)\pmod {z^\ell}.
$$
The formula has integral coefficients and diagonal entries $\beta^i$, units on the $X$ factor. It is integrally invertible. Before truncation the product rule gives
$$
                      \partial F=F(\beta\partial+A_X).
$$
After truncation the only possible error lies in the top coefficient, since differentiation of an omitted term of degree at least $\ell$ can affect at most degree $\ell-1$. The identity $1+2A_X=\beta$ gives (2) on that chain with error in one copy of the $X$ factor. For a transpose chain use $(F^t)^{-1}$, where only the chain indices are transposed. The entries belong to a commutative ring of matrices on $X$, so transposition reverses products. The error now factors through one copy of the $X$ factor, and multiplication by inverse matrices preserves the bound. Every entry still commutes with every individual block shear.

Summing the error bounds and restoring the omitted middle maps gives (2). Although $X$ comprises almost all the slots, the conjugating matrix and its inverse respect every Gaussian cut. Indeed the entries on a derivative chain for $0\le i\le j<\ell$ are
$$
       F_{ji}=\frac{A_X^{j-i}\beta^i}{(j-i)!},
       \qquad (F^{-1})_{ji}=\frac{(-A_X)^{j-i}\beta^{-j}}{(j-i)!}.
$$
The second formula follows by the inverse substitution $z\mapsto\beta^{-1}z$ and cancellation of the exponential. For $a=j-i\le N$ both are integral linear combinations of powers of $\beta$ divided by $2^a a!$. In every adapted integral monomial basis an entry of $\beta^s$ between words differing in $d$ slots of $X$ is divisible by $2^d$ for **every integer** $s$, since every one-slot power of the shear is the identity modulo two. The denominator valuation is at most $2N$. Thus only $d<3N$ survives at depth $N$. This also controls the transpose-chain formulas and the sums occurring when restoring the original basis on $R$. There are at most $N$ further changes on the slots of $R$ itself. The total normalized score displacement is $O_w(N/\sqrt m)$ and the strip estimate of Section 1 proves the assertion. All entries are integral in the original bases by the divided-power calculation.

Henceforth we work after this conjugation with $N+1$ separate blocks of $N$ slots, the original $N$ and the spare one, occupying the union $Z$ of $N^2+N$ slots. This step prevents $N$ separate approximation errors on the individual blocks from accumulating in the product for $U$.


## 3. Simultaneous diagonalization of the individual blocks

Choose an integer $h=h(N)$ tending to infinity as slowly as needed below, with $h\le N^{1/8}$. There exists a change of basis $S$ on $Z$ with both denominators of $S,S^{-1}$ bounded in valuation by $o(N)$, sending **each** of the $N+1$ individual block shears, up to a uniform rational rank fraction $o(1)$, to a diagonal matrix with entries in
$$
                           \{q_a=1+2a:1\le a\le h\}.
$$
Thus the conjugation by $SF$ sends $U$ and every one of the original $V_\omega$ to the corresponding sequences of diagonal matrices in the arithmetic graph algebra.

First consider just one block of $N$ slots. Use (1) and cut the chains into consecutive segments of length $h$. Set the remaining tails of length below $h$ to scalar $q_1$ for the block shear. Omitting the links between segments and replacing the tails costs rank fraction
$$
                        O(1/h+h/\sqrt N).
$$
On a full forward segment the block map has form
$$
          J e_i=e_i+2(u+i+1)e_{i+1}\quad (0\le i<h-1),\qquad
          J e_{h-1}=e_{h-1}
$$
with $u$ the starting index, $u+h-1\le N$. For $1\le a\le h$ and $0\le i<h$ set
$$
          L_{ai}=\frac{a^i}{(u+1)\cdots(u+i)},\qquad
          Q=\operatorname{diag}(q_a).
$$
The empty product is one. Then $LJ-QL$ vanishes on every column except possibly the last, by substitution. The matrix $L$ is invertible by Vandermonde. The entries of $L$ and its inverse have valuations at least $-O(h\log(N+1))$. For $L$ use the displayed denominators. For the inverse use Lagrange interpolation, whose denominators divide $(h-1)!$, followed by integral diagonal multiplication. On a backward segment use $(L^t)^{-1}$ by transposition. Combining these maps with the integral bases gives a single-block rational change $L_N$ satisfying
$$
 \frac{\operatorname{rank}_{\mathbb Q_2}(L_N U_{\rm block}-Q_N L_N)}
      {8^N}=O(1/h+h/\sqrt N)                                      \tag{3}
$$
for a diagonal $Q_N$ with the given alphabet. All elementary-divisor exponents of $L_N$ lie in $[-a_N,a_N]$ for $a_N=O(h\log(N+1))$, by the two denominator bounds.

Simply tensoring the denominators over all $n=N+1$ factors would cost too much. Instead take the Smith decomposition over $\mathbb Z_2$ of the rational matrix $L_N$, with integral invertible outer factors and diagonal entries $2^{v_j}$. Let $\mu_N$ be the uniform mean of the exponents $v_j$. The tensor product
$$
                S_0=2^{-\lfloor n\mu_N\rfloor} L_N^{\otimes n}
$$
has a diagonal decomposition whose exponents under uniform counting have the law of $\sum_{i=1}^n v_{j_i}-\lfloor n\mu_N\rfloor$ with independent indices. The mean lies in $[0,1)$ and the variance is at most $na_N^2$. Hence the proportion outside $[-N^{7/8},N^{7/8}]$ tends to zero by Chebyshev. Replace those diagonal entries by one, retaining the two integral invertible outer factors, to obtain $S$. This is a rational matrix construction **before** reduction modulo $2^N$. Although $S_0$ may have large denominators, $S$ and $S^{-1}$ meet the required bounds.

For one block the rational rank fraction of the intertwining error using $S_0$ is exactly that of (3), since the other $n-1$ factors are invertible. Changing $S_0$ to $S$ adds at most twice the exceptional proportion, uniformly over the block choice. Section 1 now gives the claimed conjugation. Only individual identities are needed, since the all-slot variable already acts on its own block.

## 4. Taking algebraic roots in a product of finite lists

Use the alphabet size $h$ as the level of a diagonal construction. In an algebraic closure of $k$ build finite sets $P_{j,h}$ for $0\le j\le h$. Begin with $0,1$, the first $h$ entries of a fixed enumeration of $k$, and **every** $q_a$ for $1\le a\le h$. At each step retain the preceding set, adjoin sums, products, negatives and nonzero inverses from it, and all roots of all monic polynomials of degrees from one through $j+1$ with coefficients in $P_{j,h}$ when forming $P_{j+1,h}$. Thus $k(P_{h,h})$ is a finite extension of $k$. Its degree depends only on $h$, not on the number of block variables at a stage.

For each $h$ take the regular matrices over $k\subseteq\mathbb Q_2$ of the extension of degree $d_h$. Let $b_h$ be a common nonnegative integer denominator bound in valuation for the matrices of the finite list $P_{h,h}$. Choose increasing thresholds so that for each eligible $h$ at depth $N$,
$$
                h\le N^{1/8},\qquad b_h\le \sqrt N,\qquad
                d_h\le 8^{N/2}.
$$
Use the largest eligible $h$ at each depth. This specifies the slow sequence used in Section 3.

Let $\Omega_N$ index the $8^{N^2+N}$ coordinates on $Z$ after the conjugations. Take all sequences of functions
$$
                   f_N:\Omega_N\longrightarrow P_{j,h(N)}
$$
for some fixed $j$ depending on the sequence, ignoring finitely many small depths. Reserve a further $N$ slots disjoint from $Z$. For each coordinate $\omega'\in\Omega_N$ repeat the regular matrix of $f_N(\omega')$ on their $8^N$ coordinates, putting zero on the remainder of dimension less than $d_h$. Use the direct sum over the coordinates of $Z$, tensoring by the identity on all untouched slots. The remainder has relative dimension at most $8^{-N/2}$, independent of $|\Omega_N|$.

The resulting operators form a commutative unital ring $\mathcal R$ in the arithmetic table. Indeed all matrix entries have denominator cost at most $\sqrt N$, and each fixed sum or product of matrices is read correctly after clearing denominators by central units. Sums and products are obtained coordinatewise by increasing $j$ by one. The identity misses only the negligible remainder, and the two products of any pair in reversed order coincide. Section 1 gives inclusion on the old labels, since the operators are supported on at most $N^2+2N$ slots. Our choices are identical on all frame components.

Every monic polynomial of positive degree over $\mathcal R$ has a root there. Choose representing sequences for its coefficients with a common bound $j$ increased to exceed the degree. In each coordinate choose a root, present by construction in the next list. Reading this sequence gives a root because the arithmetic readout respects each finite sum and product. This use of a **ring** avoids any assertion that arbitrary functions are elements of a field. They may have disjoint supports.

The ring contains the diagonal versions of $U$ and every $V_\omega$, and $k$. Their inverses and inverses of their nonzero polynomial combinations also lie in the ring. Indeed for a representing sequence, take the reciprocal where nonzero and zero elsewhere. The resulting operator $b$ satisfies $aba=a$ for the represented $a$ by the same coordinatewise identities. Whenever $a$ is invertible in the ambient graph algebra this forces $b=a^{-1}$. Every nonzero polynomial in these prescribed variables is invertible there by [original block independence](../gaussian-shear-rank/README.md#6-simultaneous-extension-to-many-independent-scalars) and conjugation.

Thus $\mathcal R$ contains the conjugated rational function field. Take a maximal algebraic subfield extension of this field in $\mathcal R$ by unions of chains. It is algebraically closed. Indeed an irreducible monic polynomial over it has a root in $\mathcal R$, and evaluation induces a unital homomorphism from the field obtained by adjoining an abstract root. Such a homomorphism is injective, so maximality excludes degree greater than one. Conjugating back by the inverse of $SF$ now gives $E$. Its elements and their inverses preserve all old labels by inclusion, hence every nonzero element preserves the labels setwise. Both conjugations and the coefficient readouts were identical on all frames.

## 5. Joint independence and symmetry

Let $\mathcal X=\{U\}\cup\{V_\omega\}$. Since $k$ is relatively algebraically closed in $K$ and characteristic is zero, the [two-field argument](LIFTING.md#3-two-commuting-copies-of-the-2-adic-field) gives that $E\otimes_k K$ is a domain. Localizing it at the nonzero elements of $K[\mathcal X]$ gives $E\otimes_{k(\mathcal X)}K(\mathcal X)$, a domain algebraic over $K(\mathcal X)$, hence a field. These denominators act invertibly in the original arithmetic table by original block independence. Ordinary $K$ is central there, so the multiplication map extends to a unital map from this field and is injective. All its nonzero elements preserve the old labels setwise, by inclusion for the generators and rank-nullity for inverses in the arithmetic table.

In [SYMMETRY §2](SYMMETRY.md#2-the-field-and-its-action), take the fraction field of the tensor product of the **nonordinary** copies of $K$ over $k$. It is algebraic over the rational function field on their assigned transcendence bases. Embed it in $E$ over the given identification of these bases with $\mathcal X$. Such an embedding exists by adjoining algebraic roots and extending along chains. The preceding paragraph now gives the joint embedding with the ordinary copy, preserving every prescribed basis operator. Implement all permutations of the copies as in SYMMETRY, this time identifying the full joint field diagram with its given realization in $\mathcal H$. As there, when frame permutations are required use the lift on one component and repeat it on the others. This proves the stated simultaneous strengthening.
