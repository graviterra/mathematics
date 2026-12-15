# One period, including several Frobenius orbits

Research derivation • 14 December 2026

**One modular power suffices in a range where the previous proof used 1,600 candidate elements.** The simple element is $X+X^{-1}$. A power equation for it automatically holds for every conjugate. Multiplying conjugates gives a large collection of solutions for free if that equation holds. The count can force the equation to fail at one prime while it holds at another. The second part of the proof handles several orbits, where a single evaluation loses information.

This is a conditional splitting theorem and a lower bound on the order of certain Gauss periods. The exponent and the required prime residues remain hypotheses. The examples do not prove the universal decision algorithm.

## 1. One modular power

Let $r\ge7$ be prime, $m=(r-1)/2$, $G=(\mathbb Z/r)^\times/\{1,-1\}$. Write $\zeta$ for a primitive complex $r$th root. Use either
$$
          \alpha_j=\zeta^j+\zeta^{-j}
          \quad\text{or}\quad
          \alpha_j=3+\zeta^j+\zeta^{-j},\qquad j\in G .
$$
Use $B=2$ in the first case and $B=5$ in the second. Every conjugate has absolute value at most $B$. The property required below is
$$
       \prod_{j\in G}\alpha_j^{a_j}=1,\quad
       a_j\in\mathbb Z,\quad \sum_j a_j=0
       \quad\Longrightarrow\quad a_j=0\ \text{for all }j.       \tag{1}
$$
Section 2 proves (1) for the unshifted choice at prime $m$ and the shifted choice at **every** $m$. Section 3 gives a short, checkable sufficient condition for the unshifted choice at composite $m$.

Take $r$ coprime to the input $N$ and an integer $E>0$. In $A_N=(\mathbb Z/N)[X]/\Phi_r$ compute a single difference
$$
           \alpha_1^{E+1}-\alpha_1
$$
using $X$ for $\zeta$. Compute the joint gcd of $N$ and its coefficients in the reduced basis. This takes polynomial bit time when $r$ and the bit length of $E$ are polynomial in the bit length of $N$. The factors of $N$ are used below to prove a guarantee. They are absent from this computation.

**One-orbit theorem.** Suppose distinct primes $p,q$ divide $N$, with
$$
     p\equiv\pm1\bmod r,\qquad p-1\mid E,\qquad
     q\text{ generates }G .
$$
Assume (1). If a nonnegative integer $k$ satisfies
$$
                 2B^k<q,\qquad \binom{m+k-1}{k}>E,              \tag{2}
$$
the gcd is a proper divisor of $N$. More precisely, it is divisible by $p$ and prime to $q$.

At $p$ the $p$th power fixes $\alpha_1$, so every component is in the prime field. At $q$ the invariant ring for inversion embeds in one field by evaluation at a primitive root $\xi$. Indeed, every other primitive root is $\xi^{\pm q^i}$, so its value is prescribed by symmetry and Frobenius. The roots are distinct because $q\ne r$. None of the $\alpha_j$ vanish at $\xi$. For the unshifted element a zero would imply $\xi^{4j}=1$. For the shifted element a zero places $\xi^j+\xi^{-j}=-3$ in the prime field, forcing $q\equiv\pm1$ by the quadratic with roots $\xi^{\pm j}$. We assume $m>1$.

Products of exactly $k$ conjugates with repetitions yield $\binom{m+k-1}{k}$ distinct algebraic integers by (1). They remain distinct modulo $q$ in the cyclotomic ring. A collision would give a nonzero difference $q\beta$, with $\beta$ integral and every conjugate of magnitude less than one, contradicting its nonzero integral norm. Thus they also remain distinct at $\xi$. All the conjugates at $\xi$ are powers of the first value by Frobenius. Consequently
$$
          \operatorname{ord}(\alpha_1(\xi))
                     \ \ge\ \binom{m+k-1}{k}
                    \qquad\text{if } 2B^k<q .                    \tag{3}
$$
An order greater than $E$ rules out the equation at $q$. Only one element is powered, and none of these products are enumerated.

## 2. Why equal-length products are distinct

**Unshifted, prime $m$.** Fix a generator of $G$ and label the conjugates in its cyclic order. A nonzero vector $a$ in (1) would supply the same relation for each cyclic shift by Galois conjugation. Those shifts span the rational subspace of vectors with coordinate sum zero. To see this, identify the vector with $A(U)$ of degree below $m$ in $\mathbb Q[U]/(U^m-1)$. It is divisible by $U-1$. It cannot also be divisible by the irreducible polynomial $\Phi_m$ since $m$ is prime and $A$ is nonzero of degree below $m$. The ideal it generates is therefore precisely the ideal of $U-1$.

Express a difference of any two coordinate vectors in this span and clear denominators. The two corresponding real conjugates have a ratio of finite order and hence equal absolute value. This would hold for every pair. The $m\ge3$ real conjugates are distinct since a trace $x+x^{-1}$ determines the pair $x,x^{-1}$. At most two distinct real numbers can have the same absolute value. This proves (1). There may be a product relation using all conjugates with the same nonzero exponent. Such a relation does not identify products of equal length.

**Shifted, arbitrary $m$.** Every conjugate of $3+\zeta+\zeta^{-1}$ is strictly greater than one. Their product is a rational integer greater than one. Modulo $r$ one can set $\zeta=1$, so the product reduces to $5^m\ne0$. Choose a rational prime $L$ dividing the product, necessarily different from $r$. Evaluate at a primitive $r$th root in an algebraic closure of $\mathbb F_L$. Exactly one conjugate vanishes, since the traces are all distinct and their shifted product is zero. Changing the primitive root moves the unique zero to any desired coordinate. Clear denominators in a proposed multiplicative relation and cancel common factors. Taking an evaluation that kills one surviving factor distinguishes the two sides. This actually proves independence for arbitrary product lengths. Finding $L$ is unnecessary for the algorithm.

## 3. A small certificate for composite index

For the unshifted element, pick a generator $a$ of $G$, an odd prime $\ell\nmid m$, a prime $L\equiv1\bmod r\ell$ and elements $z,y$ in $\mathbb F_L^\times$ of orders $r,\ell$ respectively. Define
$$
 y^{c_i}=(z^{a^i}+z^{-a^i})^{(L-1)/\ell},\qquad
 C(U)=\sum_{i=0}^{m-1} c_i U^i\in\mathbb F_\ell[U] .
$$
Only $\ell$ possible values are needed to read each $c_i$. The certificate condition is
$$
                \gcd(C(U),U^m-1)=U-1 .                           \tag{4}
$$
A putative integral relation of coordinate sum zero can be made primitive by dividing through by the gcd of its entries. The resulting product is a real root of unity, hence $1$ or $-1$. The displayed power kills either sign. Evaluating at all $z^{a^j}$ gives the cyclic equations $\sum_i a'_i c_{i+j}=0$ for this primitive vector $a'$. The kernel consists only of constant vectors by (4). Indeed the associated polynomial with exponents $-i$ must be a multiple of $(U^m-1)/(U-1)$ in the cyclic quotient. Its coordinate sum vanishes, so $\ell\nmid m$ makes it zero modulo $\ell$, contrary to primitivity. This proves (1).

This check uses the small auxiliary field only to rule out exact relations in characteristic zero. The unknown characteristic $q$ is handled separately by the height bound. A missing certificate at a particular $L,\ell$ gives no converse. Section 2 always permits the shifted choice with the larger height.

## 4. Several orbits and the norm constraint

Keep $p\equiv\pm1\bmod r$ and $p-1\mid E$. Now suppose $q$ has order $d>1$ in $G$ with $s=m/d$ orbits. For $N=pq$ the order is public under the residue assumption on $p$, since $N$ and $q$ represent the same class in $G$.

Write $S_d(q)=(q^d-1)/(q-1)$ and $U_d=\gcd(E,S_d(q))$. Partition the conjugates by the $s$ cosets of $\langle q\rangle$. Take exactly $k_i$ terms with repetitions from orbit $i$ and put $K=\sum_i k_i$. Under (1), the following conditions suffice for the same single-power split,
$$
           2B^K<q,\qquad
           \prod_{i=1}^s\binom{d+k_i-1}{k_i}>U_d^s.               \tag{5}
$$

**Proof.** Evaluation at one primitive root per orbit embeds the invariant reductions in a product of $s$ copies of $\mathbb F_{q^d}$. The trace argument from section 1 again gives nonzero values. If the difference vanishes at $q$, substitution $X\mapsto X^u$ makes every conjugate pass in every component. Products therefore lie in the $E$th roots of unity in every component. In any one component, all elements from a particular orbit are Frobenius conjugates. Their field norms to $\mathbb F_q$ agree. The prescribed counts $k_i$ thus fix the norm of the product in **each** component.

The ratio of any two such product values in a component has both $E$th power and $S_d(q)$th power one. This leaves at most $U_d$ choices in the component and $U_d^s$ in total. By (1) and the height argument the products are distinct in the full ring. This contradicts (5). The reasoning does not assume that evaluation in one component is injective.

When $q-1\mid E$ and $q>\sqrt N>2$, an accessible upper bound is
$$
 U_d\le\frac{E}{q-1}\gcd(q-1,S_d(q))
     =\frac{E}{q-1}\gcd(q-1,d)
     \le \left\lfloor\frac{d E}{\lfloor\sqrt N\rfloor-1}\right\rfloor .
$$
The first inequality follows by factoring $q-1$ out of $E$ in the gcd bound. One can replace the numerator factor $d$ by $\gcd(E,d)$ under these assumptions. Without the divisibility condition, the trivial bound $U_d\le E$ remains valid. For fixed $K$ the product in (5) is maximized by counts differing by at most one. Adding a term to an orbit of size-count $k$ multiplies its count by $(d+k)/(k+1)$, decreasing with $k$.

This is one way to extend the method beyond the generating-class condition of [note 158](158-growing-periods.md). A small order $d$ or many orbits can still make (5) fail. The bound complements the independent shifts and distinct orders in [note 160](160-period-excess.md).

## 5. Experiments and limitations

At $r=263$, $m=131$ is prime, and we can use the unshifted element with no labels. For the same twenty synthetic products as [note 159](159-finite-periods.md), $k=w-2$ works at every width. The [single-period table](period-single.csv) repeats each test with two exponents.

| Choice of $E$ | Rows | Guaranteed by (2) | Guaranteed by note 159 at its stated $k$ | Proper gcd |
|---|---:|---:|---:|---:|
| $195(N-1)$ | 20 | 20 | 20 | 20 |
| $787\cdot1049\cdot2621\cdot195(N-1)$ | 20 | 20 | 0 | 20 |

The multiplier was selected after examining small factors of $q^{131}-1$ across the reference inputs. This is a stress test, with the same public multiplier on every row. At nine of the twenty larger exponents $D_{131}(q)>1$, so the shortcut $D_{131}(q)=1$ in note 160 no longer applies. At width 63 the count in (2) has 169 bits, the larger $E+1$ has 164 bits and the old product count has 152 bits. Losing an earlier sufficient inequality does not imply its actual elements would fail.

The [multiple-orbit table](period-orbits.csv) gives two synthetic products for each row below. All use $E=195(N-1)$, $B=2$, the integer upper bound on $U_d$ and total length $w-2$. A direct rank calculation over $\mathbb F_\ell$ independently checked each polynomial certificate.

| $r$ | $m$ | $d$ | Orbits | $w$ | Counts | $(\ell,L)$ |
|---:|---:|---:|---:|---:|---|---|
| 197 | 98 | 49 | 2 | 30 | 14, 14 | 3, 3547 |
| 317 | 158 | 79 | 2 | 40 | 19, 19 | 3, 9511 |
| 389 | 194 | 97 | 2 | 48 | 23, 23 | 3, 9337 |
| 619 | 309 | 103 | 3 | 52 | 17, 17, 16 | 5, 43331 |

All eight products split. In every case $d$ is below the bit length of $E$, so the degree threshold of [note 114](114-extension-degrees.md) does not certify this particular orbit. At $r=619$ using 16 terms from each orbit falls short of the displayed conservative upper bound. Allocating the two remaining terms to different orbits suffices. A second implementation of the ring calculation using the real trace basis reproduced all 48 gcds. The resulting 24 yes and 24 no decisions agreed with independent base-prime carries. There are 28 distinct products, since the 20 one-orbit inputs were each used twice. See [replay details](REPLAY.md).

All of these inputs use $p=13t+1$, $q=15t+1$. Their known ratio of shifted primes allows a simple quadratic reconstruction. Also $E$ is a multiple of both prime group orders, so the ordinary full-power test passes on every integer in both fields. Other uses of an exponent, including successive halvings, may split those inputs. These experiments isolate a proof mechanism. They do not establish an advantage over all known algorithms or supply the power condition on arbitrary composites.

## 6. Relation to earlier mathematics

The order of $\xi+\xi^{-1}$ is a classical Gauss-period problem. [Ahmadi, Shparlinski and Voloch](https://arxiv.org/abs/0707.4034) count restricted partitions for a type-two period. [Mei-Chu Chang](https://math.ucr.edu/~mcc/paper/148%20GaussLarge.pdf) uses multiplicative independence in characteristic zero and reduction in large characteristic. This is important prior work for the method here. The narrower calculation in sections 1–2 obtains the entire equal-length multiset count for prime real degree by a cyclic rational subspace argument. It requires generation only modulo sign. Section 4 treats several orbits by keeping their separate product norms fixed and applies the result to a coefficient gcd at a composite input. No historical priority is asserted. The proof has been mathematically derived and checked on finite data, without a formal proof assistant.
