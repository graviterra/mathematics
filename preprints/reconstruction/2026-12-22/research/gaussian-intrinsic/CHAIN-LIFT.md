# A chain ring of arithmetic scalars with simultaneous algebraic closures

**Graviterra · Gaussian flags and reconstruction · Written proof**

The [ring of roots](FULL-FIELD.md) can be chosen to have totally ordered ideals, exact rank formulas and a single residue field. In that ring **all** the algebraic closures requested over different central subfields are determined simultaneously by residue, compatibly under inclusion.

Use the arithmetic graph algebra $A_{\rm ar}$, its [center](ARITHMETIC.md) $Z=\mathcal O/\mathfrak j$, the original all-slot shear and all prescribed block shears $\mathcal X$. Fix a coefficient field $F\subset Z$ containing the ordinary $\mathbb Q_2$. Thus reduction identifies $F$ with $Z/\mathfrak m_Z$. Write $\nu(0)=1$ in $Z$, and use normalized valuation $0\le\nu(a)<1$ for every nonzero class. For $0\le\alpha\le1$ set
$$
                t_\alpha=[2^{\lfloor\alpha N\rfloor}]\in Z.
$$
Then $t_0=1$, $t_1=0$, and $t_\alpha t_\beta$ is a central unit times $t_{\min(1,\alpha+\beta)}$. Any $z\in Z$ of valuation at least $\alpha<1$ is a multiple of $t_\alpha$, by division on representatives. At equality the quotient is a unit. These statements allow bounded rounding errors since those give central units.

Choose an algebraic closure $E$ of $F(\mathcal X)$ acting inside the arithmetic graph algebra as in [the full field theorem](FULL-FIELD.md), with every nonzero element preserving all old labels setwise and commuting with the frame permutations. The construction below requires no change of the variables. Put
$$
              R=ZE\subset A_{\rm ar}.
$$

**Theorem.** Multiplication identifies $R$ with $Z\otimes_F E$. The ring is local with residue $E$, all its ideals are comparable, and every monic polynomial over $R$ splits into linear factors there. For every $F$-independent finite list $e_1,\ldots,e_l$ in $E$ and $z_i\in Z$,
$$
          \ell\!\left(\sum_i z_i e_i\right)
                  = 1-\min_i\nu(z_i) = \max_i\ell(z_i).       \tag{1}
$$
In particular an element of $R$ invertible in $A_{\rm ar}$ has inverse in $R$. Every element preserves all old labels by inclusion and commutes with the frame permutations.

For **each** subfield $F'\subset Z$ there is a unique largest subfield $E_{F'}\subset R$ algebraic over $F'(\mathcal X)$ and containing it. This field is algebraically closed, and $F'\subset F''$ implies $E_{F'}\subset E_{F''}$. No common coefficient field containing all the $F'$ is assumed.

## 1. Rank and divisibility

The map $Z\otimes_F E\to A_{\rm ar}$ is a unital homomorphism since $Z$ is central. Take a nonzero tensor $a=\sum z_i\otimes e_i$ with $e_i$ independent over $F$. Put $\alpha=\min_i\nu(z_i)<1$ and write $a=t_\alpha b$. The residue of $b$ in $E$ is nonzero by independence, since at least one of the divided coefficients is a unit of $Z$. The kernel of reduction to $E$ is $\mathfrak m_Z\otimes_F E$. Every element of this ideal is nilpotent, being a finite sum of commuting nilpotents. Therefore $b$ is a unit of the tensor product, by lifting its residue as an element of $E$ and using a finite geometric series. Its image is a unit of $A_{\rm ar}$, so the image of $a$ has rank $\ell(t_\alpha)=1-\alpha>0$. This proves injectivity and (1).

Thus every nonzero $a\in R$ has the form $t_\alpha u$ with $u$ a unit of $R$. Define $v(a)=1-\ell(a)$, including $v(0)=1$. Then $v(ab)=\min(1,v(a)+v(b))$ and $a$ divides $b$ exactly when $v(a)\le v(b)$. Hence principal ideals are ordered, and so are all ideals. The nonunits are exactly the nilpotents, namely the kernel of the residue map.

For example, take $e_1=1$ in (1). The exact distance in operator rank from $a$ to the full arithmetic center is $\max_{i>1}\ell(z_i)$, with empty maximum zero. Indeed subtracting the scalar $z_1$ attains this value, and no scalar can affect any other coefficient. Matrices over $R$ similarly reduce by invertible row and column operations to diagonal entries $t_{\alpha_i}$ and zeroes. At each step choose a nonzero entry of smallest valuation, which divides every entry, and clear the row and column. Their image rank is $\sum_i(1-\alpha_i)$.

## 2. Splitting all monic polynomials

We use two elementary lifting facts for a commutative local ring whose maximal ideal consists of nilpotents.

* A simple root in the residue field lifts uniquely. For any lift $b$ the error $P(b)$ is nilpotent and $P'(b)$ is a unit. Replacing $b$ by $b-P(b)/P'(b)$ squares the error ideal, so finitely many steps suffice. Two roots with that residue differ by zero since their divided difference is a unit.
* A factorization of a monic polynomial into relatively prime monic factors in the residue field lifts to a factorization of the same degrees. Lift the two factors as monic $f,g$. The error coefficients of $P-fg$ generate a nilpotent ideal $I$, since there are finitely many. The linear map
$$
        (a,b)\longmapsto ag+bf,\qquad
           \deg a<\deg f,\quad\deg b<\deg g
$$
onto polynomials of degree below $\deg P$ is an isomorphism. Modulo the maximal ideal this follows by coprimality and equal dimensions, so the determinant is a unit. Solve for $P-fg$ and replace the two factors by $f+a,g+b$. The new error belongs to $I^2$. Iterate until zero.

Let $P$ be monic of degree $n\ge2$ in $R[x]$. Translate the variable to kill the coefficient of $x^{n-1}$, possible since the ring contains $\mathbb Q$. If all lower coefficients vanish, zero is a root in this coordinate. Otherwise write
$$
       P(x)=x^n+\sum_{i<n-1}a_i x^i,\qquad
       \beta=\min_{a_i\ne0}\frac{v(a_i)}{n-i}.
$$
Choose $b_i$ with $a_i=t_\beta^{n-i} b_i$, taking $b_i=0$ for zero coefficients. This is possible by divisibility. At least one $b_i$ is a unit, by the minimizing equality at a nonzero coefficient. Then
$$
      P(t_\beta y)=t_\beta^n Q(y),\qquad
      Q(y)=y^n+\sum_{i<n-1}b_i y^i.
$$
The reduction of $Q$ has two distinct roots. Otherwise over the algebraically closed residue field it is $(y-c)^n$, and its vanishing next coefficient in characteristic zero forces $c=0$, contradicting the nonzero lower coefficient. Grouping distinct roots gives a coprime factorization of positive degrees. Lift it as above. Induction on degree yields a root of $Q$, hence of $P$ after scaling and undoing the translation. No division by $t_\beta^n$ is made. Dividing out one monic linear factor at a time proves splitting.

## 3. Simultaneous algebraic closures

For $F'\subset Z$, let $L=F'(\mathcal X)$ and write $\bar L$ for its image under reduction. The variables remain algebraically independent over the residue of $F'$, so nonzero polynomial evaluations are units and reduction indeed embeds $L$. Let $E'\subset E$ be the relative algebraic closure of $\bar L$ in $E$. It is algebraically closed.

The inverse of reduction on $\bar L$ extends uniquely to an embedding $E'\to R$ lifting the inclusion $E'\subset E$. To see existence, extend over one algebraic element at a time. The minimal polynomial in the residue field over the current subfield is separable. Lift its coefficients using the current field embedding and its designated simple root by Section 2. This gives a unital embedding of the simple field extension. Unions along a well-order finish the construction. Uniqueness follows already from the simple-root property applied to the minimal polynomial of each element over $\bar L$.

The image is $E_{F'}$. Every subfield of $R$ algebraic over $L$ and containing it reduces injectively into $E'$ and must lift by the same simple-root rule. This proves maximality and uniqueness. If $F'\subset F''$, each of these minimal polynomials over $L$ also has the same lifted coefficients in $E_{F''}$. The prescribed roots there agree by uniqueness, proving the nesting assertion. This conclusion concerns subfields. For example a nonzero nilpotent is algebraic over $L$ and cannot belong to a field.

The argument also works with a pointwise self-adjoint $E$ in place of the original $E$, using the [symmetric sums in the block lift](FULL-BLOCK-LIFT.md#4-a-self-adjoint-variant) as independent variables over $F$. For this variant start with $F$ throughout the block construction. The arithmetic center is fixed by the adjoint, and $a\mapsto za+(1-z)a^*$ on the field is injective since it is unital. All the formulas above then hold in a pointwise self-adjoint ring.
