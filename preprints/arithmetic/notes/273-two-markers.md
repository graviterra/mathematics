# Two marks and one divisor table suffice for local reconstruction

Research derivation and finite checks • 15 December 2026

This note works entirely on the divisors of the original odd $N$. The input is the parity data $D_J$ of [note 272](272-binary-moments.md) with $h=1$ and $|J|\le2$. The third moment can be replaced by intersections of binary spaces. Raising the original integer to powers can be replaced by **cubing the label variable**. [Note 274](274-original-parity.md) proves that enough usable small primes exist and gives the global decoder.

## 1. Splitting a covariance matrix by its binary coefficients

Use the notation of note 272, so $q=3\bmod4$ is prime, $m=(q-1)/2$, $\mathcal A=\mathbb F_2[T]/\Phi_m(T)$ and the hidden columns $\boldsymbol\lambda_i$ are independent. Write
$$
 C=\sum_i s_i\boldsymbol\lambda_i\boldsymbol\lambda_i^t,\qquad
 s_i=r_i+r_i^2,\qquad r_i=R_{e_i}(T^{v(p_i)}).
$$
Let $C_j$ denote the binary coefficient matrix at degree $j$. An active prime has $s_i\ne0$. Only active columns appear in $C$. The images satisfy
$$
 \operatorname{im} C_j=\langle\boldsymbol\lambda_i:[T^j]s_i=1\rangle,
 \qquad
 \operatorname{im}(C_j+C_l)=\langle\boldsymbol\lambda_i:[T^j]s_i\ne[T^l]s_i\rangle.
$$
Indeed each is the product of the column matrix, a binary diagonal matrix and the transpose of the column matrix. The last map is onto. Intersections of these coordinate spans take intersections of the underlying index sets because the columns are independent.

Start from $\operatorname{im} C_j$. Inside any subspace $V$ so far obtained from this starting slice, cut by
$$
         V\cap\operatorname{im} C_l,\qquad V\cap\operatorname{im}(C_j+C_l).
$$
The first part retains columns with bit $l$ one, the second those with bit $l$ zero. For $l<j$ keep just the latter, assigning each column to its first set bit. For $l>j$ keep both nonempty parts. Omit empty or repeated coefficient matrices. At each stage the dimensions of the parts sum to at most the number of marks. The final parts are exactly the spans of columns whose coefficient vectors $s_i$ agree. If any such part has dimension above one, skip this $q$. Otherwise the unique nonzero vectors of the lines are the individual active columns.

This procedure does not require any single slice to be invertible. It handles overlapping subsets without enumerating their combinations. It also supplies a rejection criterion that does not require knowing how many primes divide $N$.

## 2. What the first moment at a cube adds

The original parities are stored by label, as a polynomial of degree below $m$ **before** reduction modulo $\Phi_m$. Form a second list by sending every label $v$ to $3v\bmod m$. This requires no further observation. In particular if $3\mid m$, the substitution must be performed on the original list. It need not respect the cyclotomic quotient.

Require the unmarked lists at $T$ and $T^3$ to be units in $\mathcal A$. Solve the two first-moment systems on the active columns. Discard an inconsistent system. For each active column retained this gives
$$
       A=R_e(z),\qquad B=R_e(z^3),\qquad z=T^{v(p)}.
$$
An inactive column with any nonzero contribution to either system would cause inconsistency, by the independence assumption. Thus dropping an inactive column cannot corrupt the data read on an accepted field.

Here is why the two values suffice. Use
$$
 H(z)=z/(1+z),\qquad U(z)=H(z)+H(z)^2=1/(z+z^{-1}).
$$
For $z=1$ the empty list either vanishes or the local marked quotient is a constant bit and the column is inactive. If $z$ has order three, an odd $e$ makes the cubed empty list singular. For even $e$, the first empty list excludes $3\mid e+1$. Then $z^{e+1}$ is either $z$ or $z^{-1}$ and $A$ is zero or one by note 272. So every active column has $z^3\ne1$. The two unit tests also ensure $z^{e+1}\ne1$ and $z^{3(e+1)}\ne1$. These statements hold at every primitive root since orders are the same in every component.

Set $u=U(z)$ and take $v=0$ for odd $e$, $v=U(z^{e+1})$ for even $e$. The basic identity is
$$
                 H(z)+H(z^3)=\frac{U(z)}{1+U(z)} .
$$
For example $H(z^3)=x^3/(1+x+x^2)$ with $x=H(z)$. Apply this and equation (1) of note 272 to obtain
$$
       s=A+A^2=u+v,\qquad a=A+B=\frac{s}{(1+u)(1+v)}.
$$
For even $e$, $u=v$ at a primitive root exactly when $z^{e+1}=z$ or $z^{-1}$, an order condition. Hence $s\ne0$ for an active column makes $s$ a unit in every component. The same holds for $a$. Consequently
$$
          \boxed{uv=1+s+s/a.}
$$

For odd $e$ this product is zero, and for even $e$ it is a unit. Thus the calculation detects the exponent parity without guessing $e$. For an odd exponent use $Z=1/s$. For an even exponent find the two solutions of
$$
                        (uv) Z^2+s Z+1=0
$$
in the short list $Z_j=T^j+T^{-j}$, taking $0\le j\le(m-1)/2$. They are $1/u,1/v$. Indeed at any fixed primitive root the list is injective since equality of the reciprocal sums gives equality up to inversion. The two actual distinct solutions belong to the list and there can be no third there, even when the coefficient algebra is a product of fields.

Translate $Z_j$ to $g^{2j}+g^{-2j}\bmod q$ via the primitive root $g$ used to label the divisors. Denote $p^2+p^{-2}$ by $x_p$ and $p^{2(e+1)}+p^{-2(e+1)}$ by $y_p$. The output modulo $q$ for this prime is
$$
          (x_p)\quad(e\ {\rm odd}),\qquad
          (x_p+y_p,\ x_py_p)\quad(e\ {\rm even}).
$$
Using the sum and product avoids an orientation decision or matching two roots between different moduli.

## 3. The collision checks

[Local enumeration](cube-labels.csv) used every log residue modulo $m$ for each eligible $q<200$ and every exponent from 1 to 16. Among 17,392 cases, 522 failed the first unit test, 434 failed the second and 412 were inactive. All remaining 8,190 odd and 7,834 even cases had the predicted output.

There were 56 groups, each at a fixed modulus and fixed covariance value $s$, containing more than one distinct output. For example this occurs already at $q=31$. The first moments and the cubed reading provide information that is missing in the covariance value by itself. If two active columns in the same input have identical values $s$, the binary splitting method of section 1 does not separate them. The full algorithm discards that modulus.
