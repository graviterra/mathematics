# One endpoint can suffice without selecting multiples

Research derivation, finite checks and an open generalization • 15 December 2026

[Note 289](289-short-prefixes.md) uses two odd endpoint numerators. [Note 290](290-one-prefix.md) combines them by selecting multiples in a longer period. Here is a family where we can **delete the first endpoint entirely**, without a multiple-selection step. There is a public rank test for other cases.

Maintain the hypotheses and notation of note 289. Take a single positive odd $j<E$ with $j\equiv2E\bmod q$. Receive the nonunit parity in each class modulo $qK$ below $jN/E$. The smallest such $j$ is less than $2q$ if $E\ge2q$.

**Theorem.** This one array determines the entire signed table (2) of note 289 with polynomial cost outside the queries if
$$
 q=d m,\qquad d=3^k,\quad k\ge1,\quad (m,6)=1,\quad q>3,
$$
and either $m=1$ or
$$
                         d\,\operatorname{ord}_m(3)>m+1 .         \tag{1}
$$
In particular, for any odd target $m$ coprime to three one can choose $d=O(m+1)$, for instance the first power of three exceeding $m+1$ with $q>3$. If $3\mid N$ remove that factor first. Given $D$ modulo $qEK$ one simply folds to $mEK$. The cutoff guarantee is for stages where the required numerator fits below $E$. One can retain the earlier shallow-stage method elsewhere. Enlarging a modulus has a real cost, so the one-endpoint result need not save work on every input.

## 1. Two binary matrices decide the matter

Normalize $C$ to 1 in the coefficient ring by relabeling each exponent by $C^{-1}\bmod q$ and reindexing $a$ the same way. This is an automorphism as $C$ is prime to $q$. All computations below apply to a residual at a single degree in $\delta$ after subtracting lower-degree terms by equation (4) of note 289. In the notation of its proof write
$$
 B(Y)=\sum_{a\in(\mathbb Z/q)^\times}b_aY^a,\quad
 S=\sum b_a,\qquad I(Y)=\sum_a\frac{b_a}{1+Y^a}.
$$
At degree zero $S=0$. There the normalized residual is
$$
                (1+Y^2)I(Y)+Y^2 B(Y^{-1}).                       \tag{2}
$$
At every positive degree the residual divided by $Y^2$ is
$$
                           I(Y)+B(Y^{-1}).                        \tag{3}
$$
These formulas follow directly from the second residual of note 289, since $H_0=I+S$. To test injectivity one may eliminate the columns of (2) on the even-sum subspace and the columns of (3) on the full space. Take as the basis for (2) the pairs of 1 with every other index. In the unmodified observation on arbitrary columns the degree-zero map is the right side of (2) plus $S$. Its column at $a=1$ vanishes, so simply omitting that column gives the same test. At width 1 only (2) is needed. Full ranks suffice for every width. A rank loss in (2) alone need not persist at higher precision because the unused higher equations can constrain earlier coefficients. These are tests of a linear space, including arrays that need not be realized by any input.

## 2. All positive degrees work at every odd composite

Suppose (3) vanishes. Replacing $Y$ by $Y^{-1}$ takes $I$ to $I+S$, so
$$
                           B(Y)+B(Y^{-1})=S.
$$
For composite $q$ the left side has only unit exponents. In the basis $Y^1,\ldots,Y^{q-1}$ the constant 1 has all coordinates equal to 1, including nonunit exponents. Hence $S=0$ and $b_a=b_{-a}$. Paired terms in $I$ now sum to constants, so $B$ is constant by (3). The same support argument forces $B=0$.

## 3. At degree zero the factor three forces a congruence

Suppose (2) vanishes with $S=0$. Since $I(Y^{-1})=I(Y)$, reflecting gives
$$
       B(Y)=(1+Y^2)I(Y),\qquad B(Y)=Y^2B(Y^{-1}).
$$
The second equality holds in the full cyclic ring modulo $Y^q-1$. It holds in the reduced ring and at $Y=1$, and the two factors of $Y^q-1$ used here are coprime. Thus the coefficients are symmetric under $a\mapsto 2-a$, with zero outside the units. If $3\mid q$, this forces $a=1\bmod3$ on the support. The class 0 is excluded by the unit condition, while the class 2 reflects to class 0.

Write $A(Y)=Y^{-1}B(Y)=P(Y^3)$, with $P$ taken modulo $Y^{q/3}-1$. We claim that $P(Z)=P(Z^3)$ on every $(q/3)$-th root of unity over the algebraic closure of the binary field. At $Z=1$ this is immediate. At any other such $Z$, sum the identity
$$
                     I(Y)=\frac{Y}{1+Y^2}A(Y)
$$
over its three cube roots. They are distinct $q$-th roots different from 1. As $a$ is prime to three, raising these roots to $a$ gives exactly the three cube roots of $Z^a$. For any $u\ne1$ here,
$$
 \sum_{x^3=u}\frac1{1+x}=\frac1{1+u},\qquad
 \sum_{x^3=u}\frac{x}{1+x^2}=\frac{u}{1+u^2}.
$$
The first follows from the logarithmic derivative of $T^3-u$ at 1. The second follows by adding the first to its square. The left side of the summed identity is therefore $I(Z)$, the right side is $ZP(Z)/(1+Z^2)$. Applying the original identity directly at $Z$ gives $ZP(Z^3)/(1+Z^2)$, proving the claim.

This is an equality of cyclic polynomials because $q/3$ is odd and the roots are simple. Iterating $k-1$ times shows that only multiples of $3^{k-1}$ can occur in $P$. Therefore every supported $a$ satisfies
$$
                              a=1\bmod d .                         \tag{4}
$$
Also $A(Y)=A(Y^3)$ on the $q$-th roots. When $m=1$, (4) leaves only the coefficient at 1, which the even-sum condition sets to zero.

## 4. The remaining relation has too many evaluation points

Take $m>1$, and fix a primitive $m$-th root $T$. Since $a=1\bmod d$, the residues $a-1\bmod m$ distinguish the supported indices by CRT. Write
$$
                 G_T(X)=\sum_a\frac{b_a}{1+X T^{a-1}} .
$$
Cubing permutes these coefficients in the sense that $G_{T^3}=G_T$. In detail, $A(Y)=A(Y^3)$ says that multiplication by three leaves the coefficient function on exponents divisible by $d$ invariant. This is a permutation there because $(3,m)=1$. Extend by zero to all those exponents before applying it.

For $U=T^{3^i}$ and any $d$-th root $\zeta$, put $X=\zeta U$. Then $X\ne1$, $X^q=1$, and (4) gives $X^{a-1}=U^{a-1}$ on the support. Thus the original identity supplies
$$
                G_T(X)=\frac{X}{(1+X)^2} A(T).
$$
There are $d\,\operatorname{ord}_m(3)$ distinct points since the groups of orders $d,m$ intersect trivially. None is a pole. If the support size is $s\le m$, multiplication by $(1+X)^2$ and all $s$ distinct linear denominators leaves a polynomial of degree at most $s+1$. Under (1) it vanishes identically. The left side can have at most a simple pole at 1. A nonzero $A(T)$ would give a double pole on the right. So $A(T)=0$ and $G_T$ vanishes identically. The poles of the summands of $G_T$ are distinct. Multiplying by each linear denominator and evaluating at its root forces each coefficient to vanish. This completes the proof. The roots of unity are used only for the proof. The actual decoder uses binary elimination and the forward map.

## 5. Evidence and open question

The [direct matrix checks](prefix-ranks.csv) built both matrices at every odd $q$ from 3 through 601 and at twelve extra moduli, through 3,861. Of the 312 moduli, 91 meet the displayed sufficient condition including the pure powers of three. All 203 odd composites tested had full rank for both maps. The proposition that (2) is injective on the even-sum subspace for **every odd composite** remains open in these notes. At primes there were losses in the constant matrix at 76 moduli and the positive matrix at 57 moduli. At $q=17$ only the former lost a dimension. At $q=3$ only the latter did.

The [independent whole-table check](prefix-basis.csv) used explicit geometric sequences on a basis of every even-sum distribution for 300 configurations. Across 20,470 basis columns the two odd endpoints of note 289 gave full rank every time. The second alone gave full rank on 201 configurations. Replacing the second endpoint by its even representative while retaining the first gave full rank on 84. The latter illustrates the need to track parity when lifting coefficients.

The [one-endpoint run](prefix-single.csv) started with the 338 two-endpoint configurations of note 290. The two rank tests accepted 195, of which 101 used the proved family. The other accepted configurations passed the explicit matrix test. The remaining 143 configurations were skipped before the scan. The single-endpoint decoder reproduced every signed cell on the accepted inputs from 8,253,643 ordinary gcd tests. It used a separate geometric-sum implementation for the lower-degree corrections. The scope is conditional on having the parity data. In particular, none of these matrix computations evaluates the original interval counts cheaply.
