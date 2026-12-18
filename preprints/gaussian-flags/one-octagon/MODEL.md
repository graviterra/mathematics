# A concrete solution of the cycle equation

The [four-direction example](../four-directions/FOUR.md) already supports the required symmetries in dimension 13 before passing to its 8,192-dimensional exterior algebra. We give the operators explicitly. This establishes that the [one-equation test](ONE.md) has nonconstant solutions. This example has error **1/2**, including after independent normalized replication.

## Input and finite checks

Use the point and covector columns $A_p,B_p$ of the [incidence certificate](../four-directions/matrices.json). The [operator file](operators.json) contains four integer matrices by rows. Here we call its last matrix $C$ to distinguish the key K in that file from the operator on exterior powers below.

| Matrix | Action on the three point labels 1, 2, 4 |
|---|---|
| $S$ | 1, 4, 2 |
| $T$ | 2, 1, 4 |
| $X$ | 1, 2, 6 |

Extend the table by binary linearity. For each of these three matrices $G$, the image $G A_p$ equals $A_{g p}$ as a subspace. Also $C A_p=B_p$. The [Lean certificate](lean/TetraStereo/Combinatorics/Thirteen.lean) repeats the incidence checks, compares all 28 transformed column blocks using explicit unimodular changes of basis, and checks the following integer identities by evaluation.

$$
S^2=T^2=X^2=I,\quad STS=TST,\quad SXS=XSX,\quad XTXT=TXTX.
$$

$$
C^\mathsf T=C,\quad C C'=2I,\quad S^\mathsf T C=CS,\quad
T^\mathsf T C=CT,\quad X^\mathsf T C=CSXS.
$$

Here $C'$ is the stored matrix named twiceInv. These equalities include the order-four test. The checks evaluate lists of integers with an explicit transpose, multiplication and four-by-four determinant formula. The following interpretation is a written proof.

## Passing to the marks

The covector subspace $B_u$ is the annihilator of the three point spaces on the line with equation $u=0$, since that line span has dimension nine. It follows that $G^{-\mathsf T}$ carries $B_u$ to $B_{g^{-\mathsf T}u}$. The exterior operator $\Lambda G$ therefore transports both kinds of flags correctly. The outside pair for the initial plane is $1,1^*$. Its exact independence follows from the decomposition $V=A_1\oplus\operatorname{ann}(B_1)$ as in the original construction. No assertion that the operators are identity on the vectors of the outside factor is needed.

To implement polarity, use the volume identification from $\Lambda^k V^*$ to $\Lambda^{13-k}V$, taking complementary coordinate monomials with their wedge signs. Compose it with $\Lambda^k C$ and take the direct sum over $k$. Denote the resulting invertible rational map by $J$. In a basis displaying $B_p$, complementing reverses the transverse count, so $J$ takes the positive reading at $p$ to the negative reading at $p^*$. Its square is scalar since $C$ is symmetric and $k(13-k)$ is even, giving the converse as well.

Each involution in the table has trace $-3$ by summing its displayed entries, hence eight eigenvalues equal to $-1$ and determinant one. Transport of a volume form then gives

$$
J(\Lambda G)J^{-1}=\Lambda(C^{-1}G^{-\mathsf T}C).
$$

Thus $J$ fixes the first two operators by conjugation and takes $\Lambda X$ to $\Lambda(SXS)$. Set $K=(\Lambda S)J$ to get the required polarity witness. The point and dual frame spans in the finite replay are distinct hyperplanes for every distinct frame pair. The shared eleven inclusion signs cancel, and two independent remaining signs each have coefficient of magnitude $1/2$. The mean square is therefore $1/2$ on both sides.
