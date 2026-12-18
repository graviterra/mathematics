# A simultaneous tensor cube costs two

**Written proof.** The exact independence requirement gives a tensor decomposition separately for each division. A stronger, tempting construction would use a single tensor cube with literal swaps and one two-factor update. The two octagon identities prohibit any improvement in elementary covariance cost in that construction. The argument allows arbitrary finite dimensions, multiplicities and score levels.

## Statement

Let the root space be $W^{\otimes 3}$ with the three initial positive readings acting in the respective factors. Write $R_{ij}$ for the same two-factor operator R acting in the ordered factors i,j and by identity on the remaining factor. Suppose

$$
R^2=I,\qquad
R_{12}R_{13}=R_{13}R_{12},\qquad
R_{13}R_{23}=R_{23}R_{13}.
$$

These identities hold for actual binary transvections acting this way. The first commutation uses the same source and the second uses the same target. They follow from the elementary group relations when the two permutations of axes are literal tensor swaps and the update in the last two factors is $I\otimes R$.

Suppose $R_{23}$ preserves the positive reading Y on the second factor, including each score cut, and takes the positive reading Z on the third to the reading Z′ for the sum of the two binary points. Under the usual independent centered variance-one frame laws,

$$
d^2(Y+Z,Y+Z')=d^2(Z,Z')=2.
$$

Adding the first reading identically to both totals preserves this equality. Thus **D is at least 2**. The same argument works for the negative move when the target reading stays fixed. The proof uses exact operator commutation. A central commutator requires a separate check.

## Why the operation becomes controlled

Extend scalars from the rationals to the complex numbers. Ranks and dimensions of intersections are unchanged. Write a minimal tensor expansion

$$
R=\sum_{i=1}^r A_i\otimes B_i,
$$

so each family is linearly independent. The first commutation gives

$$
\sum_{i,j}[A_i,A_j]\otimes B_i\otimes B_j=0,
$$

and the second gives the analogous equation with $A_i\otimes A_j\otimes[B_i,B_j]$. Hence each family separately consists of commuting operators. They need not commute across families.

Decompose each factor into simultaneous generalized eigenspaces of its own family, say $E_\alpha$ and $F_\beta$. Such a decomposition follows by successively taking generalized eigenspaces of each commuting operator. On $E_\alpha\otimes F_\beta$, R is a scalar plus a nilpotent operator. Indeed every nonscalar term is a product involving at least one of finitely many commuting nilpotents, so a high enough power of their sum vanishes. Since the polynomial $t^2-1$ has distinct roots, R is diagonalizable. On this block it must therefore be a scalar, necessarily 1 or −1.

In particular R acts on $E_\alpha\otimes W$ as $I\otimes U_\alpha$ for a fixed involution $U_\alpha$. This conclusion is the step for which both commutations matter.

## The spectator cannot absorb any displacement

Preservation of a cut $Y_c\otimes W$ by R implies $A_i Y_c\subseteq Y_c$ for each i. Compose R with inclusion of that cut and projection of the first output factor onto $W/Y_c$, then use linear independence of the $B_i$. Consequently Y splits across the $E_\alpha$, since the generalized eigenspace projections are polynomials in the commuting operators.

Choose a basis of each $E_\alpha$ adapted to Y, and for each such basis vector use a common splitting of Z and $U_\alpha Z$ on the remaining factor. This gives a simultaneous basis for Y, Z and Z′. The two totals read $y+z$ and $y+z'$ in this basis. Their squared difference is exactly $(z-z')^2$. The first tensor factor is unchanged and may be added in its own adapted basis.

The two distinct binary points for Z and Z′ extend to a frame. Their scores are therefore independent, centered and of variance one, giving mean squared difference 2. This excludes only the simultaneous tensor-cube proposal. In particular a tensor splitting of each individual marked division does not require its symmetry operators to be identity on the spectator. The missing flexibility is precisely where a smaller-cost model must depart from the stated hypotheses.

[The complete binary relations force a classical model.](TENSOR-RIGIDITY.md)
