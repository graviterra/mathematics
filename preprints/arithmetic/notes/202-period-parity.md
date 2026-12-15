# A discriminant correction reduces a hit to one parity

Research derivation • 15 December 2026

The [avoidance slope](201-avoidance-slope.md) uses several exact counts to recover the full product in one direction. For the yes/no criterion of [note 192](192-period-gap.md) it suffices to compute **one bit of one univariate count** after a polynomial-time precheck. The correction sometimes reveals information more precise than the requested hit.

Let $N>1$ be odd and use a nonzero character of **odd prime** order $\ell$ as in [note 196](196-interval-masses.md), with squarefree conductor $f$ coprime to $N$. Let $F$ denote its monic integer period polynomial, $\Delta$ its discriminant, and
$$
 g=\gcd(N,\Delta),\quad
 J_F(N)=\sum_{x=0}^{N-1}\left(\frac{F(x)}N\right)\pmod2 .
$$
The symbol is the Jacobi symbol including zero on nonunits. Write $B$ for the bit that some prime dividing $N$ is in the character kernel. Then
$$
 \boxed{B=[g>1]\ \lor\ [J_F(N)=0].}
$$
Only if $g=1$ is the second input needed. Equivalently, with zero discriminant gcd obstruction removed, the parity of the number of **nonunit** values is the hit bit, since $N$ is odd.

## 1. A collision is a witness

At any $p\mid N$ the conjugate periods form one of two Frobenius actions. On a miss Frobenius shifts the indices by a nonzero member of $\mathbb F_\ell$. If two entries agree in one component, all their simultaneous shifts agree. The nonzero difference between the indices generates the whole group. Thus every entry is equal in that component. Changing the primitive root merely permutes the entries, so they agree in every component. The primitive-power basis argument of note 196 rules this out. It follows that on a miss there are no rational roots **and no collisions even over the algebraic closure**.

On a hit all entries are rational modulo $p$. If $p\nmid\Delta$ there are exactly $\ell$ distinct roots. If $p\mid\Delta$ there are fewer than $\ell$ distinct roots and at least one. Consequently every prime in $g$ is a hit. Its saturation $\gcd(N,g^b)$, where $b$ is the bit length, is a certified divisor of the target $H_z$. This step alone only uses a resultant and a gcd.

When $g=1$, the number of unit values is
$$
      \prod_{p^e\parallel N}p^{e-1}(p-r_p),\qquad r_p\in\{0,\ell\}.
$$
Every factor is odd on a miss and even on a hit. Modulo two the Jacobi symbol equals the unit indicator at every argument, also for repeated primes of $N$. This proves the formula. A zero character has known answer one. The even order $\ell=2$ does not obey this parity argument.

One may also divide out the saturated obstruction and test the remaining part. If the remaining modulus is one, report no further hits. This refinement allows a single direction to certify that the collected block was the whole mass when the remaining parity is odd.

## 2. A distinction that survived when the averages were tied

For the controls at $11,31,41$ with quotient order five, the labels of 281 and 283 are $(4,4,1)$ and $(3,3,2)$. One is twice the other, so **every** zero test either admits both or admits neither. At their product $79523$ the [window experiment](interval-masses.csv) obtained no proper gcd in 186 windows. Yet for $z=(1,3,4)$ one has
$$
 F(X)=X^5+X^4-5592X^3-37469X^2+4384889X-11397517
$$
and
$$
 \Delta=(11\cdot31\cdot41)^4(281\cdot311\cdot22051)^2,
 \qquad \gcd(79523,\Delta)=281 .
$$
Both primes split. Direct evaluation gives roots $37,51,137,168$ modulo 281 and $40,117,218,223,250$ modulo 283. Only one prime has merged conjugates for this particular choice of period. This extra information depends on the representative chosen to express the field. It is invisible to the projective incidence data. A separation here is consistent with perfectly accurate grouped averages.

## 3. What the checks establish

The [direct table](period-parity.csv) contains 496 decisions on 16 inputs, including 195 hits. Naive unit-count parity missed 83 hits. The discriminant precheck certified 108 hits, with 107 proper saturated divisors and one entire modulus. The remaining 388 parity queries found the other 87 hits. All corrected decisions agreed with the independent prime labels. Every local collision test agreed with a direct count of distinct rational roots. The supplier scanned all residues for these small inputs. Parities for prechecked cases were computed as diagnostics as well.

For this fixed set of 31 polynomials the largest absolute discriminant has 118 bits. The five ordinary products in [the width controls](183-width-tests.md) have primes of at least 129 bits. Each nonzero discriminant is smaller than every one of these primes. [All 155 public gcds](fixed-discriminants.csv) were one, as forced by the size bound. We did not enumerate the long character sums there.

There is a broader limitation to using a fixed table. A finite, input-independent family can expose through its nonzero discriminants only primes dividing their product. Even a family depending solely on bit length with polynomially many entries of polynomial bit length covers at most polynomially many distinct prime divisors at that length. This does not rule out choosing polynomials using the actual integer $N$.

## 4. Remaining arithmetic task

For the clean case it suffices to compute the parity of the complete Jacobi sum above. Evaluating one term is easy. The sum still contains $N$ terms. Any ordinary sign character of the cyclic order-$\ell$ permutation group is trivial, since a homomorphism from an odd-order group to two signs has trivial image. In particular the sign of the Frobenius permutation alone cannot separate an $\ell$-cycle from the identity. This is a limitation of that particular shortcut.

Under the explicit prime supply assumptions of [notes 191](191-cyclotomic-growth.md) and [192](192-period-gap.md), a polynomial-time supplier of these parities on the prescribed inputs would recover all factors and then all averages. The bit identity itself, the gcd precheck and the failure of the fixed table at large widths are unconditional. No polynomial-time supplier is proved here.
