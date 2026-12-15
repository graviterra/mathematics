# Exactly what the paired binary derivative forgets

Research derivation and finite checks • 15 December 2026

The unknown shift in [note 281](281-signed-sums.md) is one example of an invisible transformation. The full class has a short test, and the range has an explicit linear description.

Let $A$ be a product of $f$ finite fields of characteristic two of total binary dimension $d$. Let $W\ge4$ be a power of two and $R=A[V]/(V^W-1)$. Write $\iota$ for $V\mapsto V^{-1}$ fixing $A$, and $\partial=V\,d/dV$. For $D$ a unit define
$$
   L(D)=\frac{\partial D}{D},\qquad
   \rho(D)_i=[V^i]L(D)+[V^{-i}]L(D),\quad
                         1\le i<W/2,\ i\text{ odd}.
$$
This is the vector before the last linear inversion of [note 276](276-layer-derivative.md). It is a homomorphism from multiplication to addition.

**Two inputs.** For any two units $D,F$,
$$
 \boxed{\quad\rho(D)=\rho(F)
   \quad\Longleftrightarrow\quad
       (D/F)\,\iota(D/F)\ \text{is a square in }R^\times .\quad}         \tag{1}
$$
Thus, after quotienting by squares, the ratio must be fixed by reflection. This is a concrete instance of gauge invariance in the sense of changing a representative without changing the observation.

**All outputs.** A vector $y$ occurs exactly when the sum of its entries has absolute trace zero in every field of $A$. Consequently the binary rank of the output on all units is
$$
                              dW/4-f .                                  \tag{2}
$$
Every admissible vector can be realized by polynomial-size binary linear algebra when the coefficient algebra is given explicitly. These statements concern arbitrary units. The units arising from actual divisor lists can obey more restrictions.

## 1. The test on a ratio

On $R$ the operator $\partial$ is projection onto the odd powers of $V$. In particular $\partial^2=\partial$ and $\partial$ commutes with $\iota$. The quotient rule gives
$$
                       \partial L(D)=L(D)+L(D)^2.                       \tag{3}
$$
Take $B=D/F$, $C=B\iota(B)$. Then $L(C)=L(B)+\iota L(B)$ is symmetric, with value zero at $V=1$. Its odd coefficients vanish precisely when the paired readings of $D,F$ agree. By (3) this is equivalent to $L(C)$ being idempotent. An idempotent with value zero at 1 is zero because it lies in the nilpotent ideal $(V+1)$. Thus $\partial C=0$. This says exactly that only even powers occur. Every such element is a square, by taking coefficient square roots and halving exponents. Conversely every square has only even powers and zero derivative. A square root of a unit is a unit. This proves (1).

Squares, scalar factors times monomials and reflection-invariant units are all invisible. The description by (1) also covers mixtures. For example over $\mathbb F_4$ with $W=4$, $1+V+V^2$ is a unit and its product with the reflection is 1. It has both parities of exponents and is not reflection-invariant.

## 2. The range of the unpaired logarithmic derivative

Write $L=\sum_i l_i V^i$. Equation (3) states that the even part of $L$ equals $L^2$. Thus for $0\le j<W/2$,
$$
                         l_{2j}=l_j^2+l_{j+W/2}^2 .
$$
Starting with the odd coefficients, this determines every nonzero even coefficient in increasing two-adic valuation. The coefficient at $W/2$ is $(\sum_{i\text{ odd}}l_i)^{W/2}$. This follows by doubling indices repeatedly, with the odd residues being exactly the preimages of $W/2$ under multiplication by $W/2$. The remaining equation becomes
$$
                     l_0+l_0^2=(\sum_{i\text{ odd}}l_i)^W .              \tag{4}
$$
In a binary field the image of $x\mapsto x+x^2$ is precisely the trace-zero space. Its kernel is $\{0,1\}$, trace annihilates the image, and the absolute trace polynomial is nonzero of degree less than the field size. Trace is unchanged by Frobenius powers. Thus the odd coefficients have just one binary constraint per field and each admissible choice allows $2^f$ constants. There are $2^{dW/2}$ solutions of (3).

All these solutions occur. The kernel of $L$ on units consists of even-power units, with size $|A^\times|\,|A|^{W/2-1}$. The whole unit group has size $|A^\times|\,|A|^{W-1}$ because being a unit is decided at $V=1$. Dividing gives exactly the solution count above. This counts homomorphism images and makes no independence assumption on the coefficients.

## 3. Paired range and constructive lifting

Pairing preserves the sum of all odd coefficients. For any $y$ satisfying the stated trace test, put its entries on the lower odd indices and put zero on the upper odd indices. Fill in the nonzero even indices as above and solve (4) by binary linear algebra. The preceding count proves that the resulting $L$ has a unit preimage. Solve
$$
                     \partial D=LD,\qquad D(1)=1 .
$$
These are linear equations in $D$. The normalization is available by dividing any unit solution by its value at 1. Every normalized solution is a unit. This proves the constructive assertion and (2). The same test can be implemented without explicit field splitting by testing (4) for consistency in $A$.

A useful check of (1) is the following equivalent condition. Two units are indistinguishable if and only if the product of each with its reflection has the same class modulo squares. A candidate algorithm can therefore compute that class alone, without producing the full divisor distribution. The class is still unknown for the input of interest. The existence of many representatives does not select the desired class.

## 4. Evidence

The [complete small rings](reflection-units.csv) checked (1) against the identity on 192, 49,152 and 61,440 units respectively. They found 2, 8 and 8 outputs, with equal fiber sizes in each ring. In the smallest ring all 36,864 ordered products were also checked for additivity.

The [generator tests](reflection-ranks.csv) used $A=\mathbb F_2[T]/\Phi_\ell$ at all odd primes through 73 and $W=4,8,16,32$. Here every field degree is the order of 2 modulo $\ell$ by Frobenius orbits on the primitive roots. Across 80 tests the sum of output dimensions was 10,190 in ambient dimension 10,350. The 160 missing bits agree with the number of component trace equations. All 20,700 generator readings satisfied their trace equations.

For these tests a basis of units modulo squares is given by $1+T^j(1+V)^i$ for odd $1\le i<W$ and $0\le j<d$. Indeed a nonempty product has a nonzero coefficient at the least selected odd degree in $1+V$, by independence of the $T^j$. It cannot be a square. There are $dW/2$ such generators, the dimension given by the unit-group count. The rank checks therefore examine generation of the full output space.
