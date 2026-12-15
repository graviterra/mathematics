# Separating local primes with binary moments of Jacobi symbols

Research derivation and exploratory checks • 15 December 2026

The [cyclic filter](271-cyclic-filter.md) used a large power of the original integer and a residue with many digits. Here the measurement is parity. The first construction in this note uses three marks on divisors of $N^2$ and one on divisors of $N^4$. [Note 273](273-two-markers.md) removes the third mark and [note 274](274-original-parity.md) removes both powers of the input.

## 1. Giving each hidden prime a binary vector

Let $N>1$ be odd. For analysis write $N=\prod_{i=1}^t p_i^{e_i}$. Choose $k$ units $a_j$ modulo $N$. At each positive divisor $d$ of a power of $N$ take a bit
$$
                 \lambda_j(d)=[(a_j/d)=-1]
$$
using the Jacobi symbol, with value $+1$ for the symbol at $d=1$. This bit is additive on products over $\mathbb F_2$. Its evaluation on a supplied divisor needs no prime factorization. Write $\lambda_i$ in bold as $\boldsymbol\lambda_i=(\lambda_j(p_i))_{j=1}^k$ for the column belonging to prime $p_i$. No assumption is made that these columns are known to the decoder.

For independent uniform units the matrix of columns has independent uniform entries by CRT and the two equally sized sign classes at each odd prime. Any fixed nonzero linear combination of columns vanishes with probability $2^{-k}$. The chance of dependence is at most $(2^t-1)2^{-k}$. Taking $k=b+c$ for bit length $b$ gives error below $2^{-c}$. Unit sampling by rejection has expected polynomial cost since $\prod_{i=1}^t(1-1/p_i)\ge1/(t+1)$ when primes are sorted. A nonunit draw may give a proper divisor directly. The tests below used short fixed lists to exercise both success and failure.

## 2. The data and its local decomposition

Take a prime $q=3\bmod4$ with $q>3$ and $q\nmid N$, put $m=(q-1)/2$, and use the additive log $v(d)$ modulo $m$ to a primitive root $g$ modulo $q$. It labels $d$ up to sign and can be tabulated in time polynomial in $q$. Use
$$
        \mathcal A=\mathbb F_2[T]/\Phi_m(T).
$$
Here $\Phi_m$ is the cyclotomic polynomial reduced modulo two. It is squarefree for odd $m$, since $T^m-1$ is. Its roots are exactly the primitive roots of order $m$ in the algebraic closure. Arithmetic and unit tests use polynomial remainders and gcds. A field construction is unnecessary.

For $n=N^h$ and a set $J$ of mark indices let
$$
 D_J=\sum_{d\mid n} T^{v(d)}\prod_{j\in J}\lambda_j(d).
$$
The coefficient list before cyclotomic reduction consists of $m$ parities. Repetitions of a mark have the effect of one copy. Use $D=D_\varnothing$. When $D$ is a unit put $M_J=D_J/D$. These quotients behave like normalized moments in a commutative algebra. Positivity has no role.

Write $z_i=T^{v(p_i)}$, $a=he_i$ locally, and define
$$
 W_a(z)=\sum_{j=0}^a z^j,\qquad
 O_a(z)=\sum_{0\le j\le a,\ j\ {\rm odd}} z^j,\qquad
 R_a(z)=O_a(z)/W_a(z).
$$
The empty table is $D=\prod_i W_{he_i}(z_i)$, so a unit $D$ implies each denominator is a unit. Under the normalized product weights, the exponent parity at $p_i$ has first and all higher positive moments $r_i=R_{he_i}(z_i)$, because the parity is a bit. The vector of marks is the sum of the corresponding columns times these bits. This follows by expanding finite products and is valid in characteristic two.

## 3. Connected moments isolate a single prime

For indices $j,k,l$ define
$$
 C_{jk}=M_{jk}+M_jM_k,\qquad
 U_{jkl}=M_{jkl}+M_j M_{kl}+M_k M_{jl}+M_l M_{jk}.
$$
Put $s_i=r_i+r_i^2$. Then
$$
 C=\sum_i s_i\boldsymbol\lambda_i\boldsymbol\lambda_i^t,\qquad
 U_{jkl}=\sum_i s_i\lambda_j(p_i)\lambda_k(p_i)\lambda_l(p_i).
$$
Indeed in the second moment two distinct indices occur twice. In the third, three distinct prime indices occur four times and a term with two equal indices cancels with the corresponding product of moments, leaving two identical cross terms that cancel too. A single prime contributes $r_i+3r_i^2=r_i+r_i^2$. This proof also allows repeated mark indices.

Call a prime active if $s_i\ne0$. Expand all entries in the binary polynomial basis of $\mathcal A$. Assume the hidden columns independent. The collective binary row span of the coefficient matrices of $C$ is exactly the span of the active columns. In each bit slice the diagonal weights are zero or one, and the transpose of a matrix of independent columns maps onto the full space of coordinates. A bit slice therefore has image precisely the span of its selected columns.

For each $l$, sending any row of any bit slice of $C$ to the matching row of $U_{..l}$ gives the linear endomorphism on this span that multiplies each $\boldsymbol\lambda_i$ by its own bit $\lambda_l(p_i)$. Existence proves consistency and the spanning property proves uniqueness. Select independent rows and find the map by elimination. Split the span successively into the image and kernel of each such map on each current subspace. These commuting maps have distinct binary profiles for distinct columns, so every surviving subspace ends up a line. Each line has just one nonzero vector, the required column. At any stage there are at most $k$ nonempty subspaces.

If all primes are active, the first moments give all $r_i$ by the linear system $M_j=\sum_i r_i\lambda_j(p_i)$. This also works when all inactive primes have $r_i=0$. An inactive prime with $r_i=1$ can make that system inconsistent. Discard the affected modulus. When reading another table at the same modulus one must test consistency there too.

## 4. An identity that removes the exponent

Put $H(z)=z/(1+z)$. Formal logarithmic differentiation of the geometric sum in characteristic two gives
$$
              R_a(z)=H(z)+[a\text{ even}]H(z^{a+1})                 \tag{1}
$$
when the displayed denominators are units. Use a prime $p_i$ with $z=z_i$ and set $e=e_i$. The two tables $N^2$ and $N^4$ give
$$
       A=H(z)+H(z^{2e+1}),\qquad B=H(z)+H(z^{4e+1}).
$$
Writing $x=H(z)$, the three values $x,x+A,x+B$ correspond to arguments in geometric progression. Substituting $H^{-1}(y)=y/(1+y)$ in that progression and clearing denominators gives
$$
     B(x^2+x)=(1+B)A^2,\qquad
              z+z^{-1}=\frac{B}{(1+B)A^2}.
$$
The divisions are legal, for example, when the order of $z$ exceeds $4e+1$. More generally the direct identities and unit checks suffice on a nontrivial component with the indicated denominators. This recovers the label up to inversion. In the ring, $T^j+T^{-j}$ identifies $j$ modulo $m$ up to sign by the quadratic with these reciprocal roots at a primitive root. Thus $p_i^2+p_i^{-2}\bmod q$ is $g^{2j}+g^{-2j}\bmod q$.

## 5. Experiment

[The initial comparison](paired-powers.csv) covers every odd integer from 3 to 511, using eight marks. Three lists were dependent. The audit used known factors to identify dependence and to require complete active sets, making this a local identity test. Of 1,782 accepted modulus and input pairs, the recovered prime entries numbered 2,851, including 247 with even prime exponent. Every entry agreed with the direct residue formula. The original-input decoder of note 274 removes the need for that audit-side selection.

The data are still sums over divisors. The passage to binary counts removes large weights from individual terms. It does not give a polynomial-time method to select the terms.
