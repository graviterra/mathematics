# One local residue contains every primary factor

Research derivation • 14 December 2026

The pole considered in [note 70](70-prime-filter-audit.md) has a useful higher-precision interpretation even with repeated primes. It can be specified using just $N$, without choosing test primes, gcd filters, character labels or a factorization. The distinction between a residue over a ring and an ordinary rational residue is essential.

Let $N\ge2$ have $b$ bits. Choose $w$ maximal with $(w+1)!\le N$, and $K=2w$. There are at most $w$ different primes dividing $N$ by ordering the primes. Work over $R=\mathbb Z/N^K\mathbb Z$ and use the ring of formal Laurent series with only finitely many negative powers. Put $X=1+Y$.

**Theorem.** The single element
$$
               \rho=[Y^{-1}]\frac{X^{N-1}}{X^N-1}
                              \quad\text{in }R((Y))                 \tag{1}
$$
exists, is a unit, and determines the complete factorization of $N$ by deterministic polynomial-time integer arithmetic. Its description uses $O(b)$ bits and the answer at most $Kb$ bits. The converse is also polynomial. A second expression for the very same answer is one diagonal entry of a rational matrix on a cycle, reduced after cancellations.

**Efficiently extracting (1) from its short description is unresolved.** The rational function is specified by a repeated-squaring circuit. Expanding its denominator costs exponential time in the general case. The results below isolate the exact local quantity required.

## 1. Calculating in each primary component

Write $P=p^e\parallel N$, $q=N/P$. Over $R_P=\mathbb Z/P^K\mathbb Z$ the polynomial $X^P-1$ is $Y^P$ modulo $p$. Thus in $R_P((Y))$ it is a unit, with inverse
$$
         Y^{-P}\sum_{j=0}^{eK-1}(-B)^j,\qquad
         B=Y^{-P}(X^P-1)-1 .
$$
All coefficients of $B$ are multiples of $p$ and its powers of $Y$ are strictly negative. Also $U(X^P)=1+X^P+\cdots+X^{(q-1)P}$ has constant term $q$ at $Y=0$, a unit. Hence $X^N-1=(X^P-1)U(X^P)$ is invertible here. CRT combines the componentwise Laurent inverses, of which there are finitely many.

In this ring
$$
 \frac{X^{N-1}}{X^N-1}-
      \frac{1}{q}\frac{X^{P-1}}{X^P-1}
 =
 \frac{X^{P-1}}{qU(X^P)}
      \frac{q(X^P)^{q-1}-U(X^P)}{X^P-1}.
$$
The last quotient is polynomial because its numerator vanishes when $X^P=1$. Thus the right side has no negative powers of $Y$. In the Laurent expansion of $X^{P-1}/(X^P-1)$ only the top monomial of $X^{P-1}$ times $Y^{-P}$ can contribute to $Y^{-1}$, with coefficient one. We have proved
$$
                 \boxed{\rho\equiv q^{-1}\pmod{P^K}.}             \tag{2}
$$
This proof includes $p=2$. The ordinary residue over the rationals at $X=1$ would be $1/N$, which cannot be reduced modulo $N$. It answers a different question.

## 2. Recovering integer moments without lifting individual primes

Let $P_i$ be the different full prime-power blocks of $N$, $q_i=N/P_i$, and $V=\rho^{-1}\bmod N^K$. The key step is to **move the modulus together with the exponent**. For every $2\le j\le K$,
$$
                \boxed{[V^j]_{N^j}=\sum_i q_i^j} .                 \tag{3}
$$
Modulo $P_i^j$, (2) says $V^j=q_i^j$, and every other $q_h^j$ is zero. This gives the congruence modulo $N^j$. It gives equality of integers since
$$
             \sum_i P_i^{-j}\le\sum_{a=2}^{\infty}a^{-2}
                       <\sum_{a=2}^{\infty}\frac1{a(a-1)}=1 .
$$
In particular the least nonnegative representative already has the right magnitude. This avoids guessing how many multiples of the modulus to add. For distinct semiprimes even $V\bmod N$ equals $p+q$ since $p+q<N$. Thus precision $K=1$ suffices in that special case.

Use the even indices in (3) as $s_j=\sum_i(q_i^2)^j$ for $1\le j\le w$. Starting at $c_0=1$ compute
$$
             c_j=-\frac1j\sum_{i=1}^j c_{j-i}s_i .
$$
By logarithmic differentiation these are the coefficients of $\prod_i(1-q_i^2Z)$, padded with zeros through degree $w$. The divisions are exact over the integers. Remove trailing zeros and reverse the polynomial to obtain the monic polynomial with roots $q_i^2$. The positive-root bisection in [note 65](65-small-grid-factoring.md) recovers the roots. Exact square roots and $N/q_i$ give the full blocks, whose primes and exponents can be recovered by integer roots and primality testing. Arithmetic lengths are polynomial since $w\le b$ and $q_i\le N$. The converse uses (2) and ordinary CRT.

For instance $N=45$ gives $P_1=9,P_2=5$. At $K=6$ the result is $\rho=1725482639$ modulo $45^6$. The first two even power sums are 106 and 7186. These give $Z^2-106Z+2025$ with roots 25 and 81. No individual residue at a hidden prime was used by this reconstruction.

## 3. The same number as one diagonal entry

Let $C$ be the cyclic shift on $N$ coordinates and write $B=I-C$. For positive integers $K,L$ consider
$$
     T=N^K,\qquad
     \Theta(N,K,L)=\left[T\big(TI+B^L\big)^{-1}\right]_{00}
                                                        \tag{4}
$$
over the rationals. If
$$
                      \lfloor L/P\rfloor\ge2eK
                        \quad\text{for all }P=p^e\parallel N,      \tag{5}
$$
then the matrix is invertible, the reduced denominator of $\Theta$ is coprime to $N$, and
$$
                   \Theta(N,K,L)\equiv\rho\pmod{N^K}.
$$
The unconditional public choice $L=2bKN$ suffices. Condition (5) is only sufficient.

**Proof.** In the cyclic polynomial ring $\mathbb Z_{(p)}[X]/(X^N-1)$ over rationals with denominator prime to $p$, multiplication by $X$ acts as $C$. Define
$$
              E=\frac1q\sum_{j=0}^{q-1} X^{Pj}.
$$
Then $E^2=E$, $X^P E=E$ and the constant coordinate of $E$ is $1/q$. In the part with identity $E$ one has $(1-X)^P E\in p E R'$ for the cyclic ring $R'$, by reduction modulo $p$. Thus $B^L E$ is divisible by $p^{2eK}$ under (5). Dividing by $T$ in this part gives a multiple of $p^{eK}$. Consequently $T/(T+B^L)$ here is integral and agrees with the identity modulo $p^{eK}$.

On the complementary part with identity $1-E$, the element $1-X$ is invertible, since $1-E$ is a polynomial multiple of $1-X$. Thus $T+B^L$ is invertible on that part and $T/(T+B^L)$ is zero modulo $p^{eK}$. In both uses, invertibility after a multiple-of-$p$ perturbation of a unit follows by taking the multiplication matrix, whose determinant is a unit in $\mathbb Z_{(p)}$. Equivalently apply this to the full cyclic module by extending the operator as identity on the other part.

The rational operator therefore exists and is congruent to $E$ in this local ring at precision $p^{eK}$. Taking its constant coordinate and combining the different primes proves the claim. The idempotents in the proof are not needed in the definition of (4).

## 4. Cost and verification

[The direct matrix test](cycle-residue.csv) formed rational entries for 34 inputs including even integers, repeated factors and 105. It used the symmetric Laplacian $2I-C-C^{-1}$ to reduce the linear system by reflection. For an even multiple $H$ of $N$, its $H$-th power is exactly $B^{2H}$ since $2I-C-C^{-1}=-C^{-1}B^2$. The column labelled L in the table is that **Laplacian exponent $H$**, so the directed exponent in (4) is twice the column. Every rational entry matched (2), and (3) and Newton reconstruction recovered every factor. At 105 the reduced denominator of the rational entry had 31,380 bits. The required modular result had at most 42 bits.

[The separate moment census](cycle-moments.csv) checked all 8,190 inputs from 2 through 8191, including 3,209 with repeated prime factors. It supplied the residue by CRT using known prime powers and tested the subsequent calculations. It did not build 8,190 matrices. See [the replay guide](REPLAY.md).

Reflection reduces the number of matrix coordinates to $\lfloor N/2\rfloor+1$. This still grows exponentially in the bit length. Only the modular result of (4) is required, but reducing $T$ to zero before taking the inverse would make the matrix singular. [Note 72](72-cycle-threshold.md) isolates a different threshold in the same family at much lower precision.
