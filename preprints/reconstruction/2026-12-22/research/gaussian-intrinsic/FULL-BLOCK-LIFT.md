# All prescribed block shears extend to an algebraically closed field in the arithmetic table

**Graviterra · Gaussian flags and reconstruction · Written proof**

The countability restriction on prescribed shears in [the arithmetic lifting construction](ARITHMETIC-LIFT.md) can be removed. The key is to construct continuum many mutually commuting matrix algebras **before** adjoining any roots. A finite extension uses one fresh matrix algebra. All the original shear operators stay unchanged.

Write $K=\mathbb Q_2$, $B$ for the old constant field, $k$ for its relative algebraic closure in $K$, and $M_a$ for the ordinary action of $a\in K$. Use the original arithmetic function space, its table $\mathcal H$, the old Gaussian labels $D$ and the actual frame permutations. Write
$$
                   X=\{U\}\cup\{V_\omega:\omega\in2^{\mathbb N}\}
$$
for the all-slot shear and **every** original independent block shear of [the block construction](../gaussian-shear-rank/README.md#6-simultaneous-extension-to-many-independent-scalars).

**Theorem.** An algebraic closure of $k(X)$ acts by graphs in $\mathcal H$, extending the specified action on $k(X)$, commuting with the frame permutations and preserving every old label setwise for every nonzero element. The same conclusion holds with $K(X)$ as base field. These assertions hold for the given free ultrafilter.

Consequently fix any algebraically independent family $(c_i)_{i\in I}$ in $K$ over $k$ and an injective match of this family with a subset of $X$, writing $T_i$ for its matched operators. There exists a field embedding $\iota:K\hookrightarrow\operatorname{End}_{\mathbb Q}(W)$ by arithmetic graphs preserving $D$ and commuting with the 168 frame permutations, such that
$$
        \iota(c_i)=T_i\quad(i\in I),\qquad
        \iota|_k=M|_k,\qquad
        M_K\cap\iota(K)=M_k .
$$
The product map $K\otimes_k K\to\operatorname{End}_{\mathbb Q}(W)$ is injective and takes each nonzero element to a unit of the arithmetic graph ring. A single rational involution fixing $D$ and commuting with the frame permutations exchanges the two copies element by element. In particular **any prescribed bijection from a transcendence basis of $K/k$ to the full list $X$** is allowed.

## 1. A simultaneous supply of matrix units

At depth $N$ reserve $b=N$ exterior slots outside the original $N$ blocks of $N$ slots each. We may also install another $N$ blocks of $N$ slots each disjoint from both sets for the last part of the proof, since $2N^2+N\le2N^4$ for large $N$. The all-slot shear acts on the reserved slots as usual. As in [the multiplicity calculation](ARITHMETIC-LIFT.md#2-matrix-multiplicity-on-a-negligible-fraction-of-the-slots), its action on these slots is $I_{2^N}\otimes H_N$ after integral basis reordering. Indeed each slot is the direct sum of two copies of one four-dimensional operator.

For $r\ge1$ set
$$
                          D_r=(r!)^{2^r}.
$$
Take the largest $r=r(N)$ for which $D_r\le 2^{N/2}$. Then $r(N)\to\infty$. Partition the multiplicity factor of dimension $2^N$ into copies of the free module of rank $D_r$ and a remainder of rank below $D_r$. Identify each copy as a tensor product of $2^r$ factors of rank $r!$, indexed by the length-$r$ binary words.

For every infinite binary string $\alpha$ and positive integer $d$, define $d^2$ sequences of operators as follows. When $r\ge d$, use the tensor factor indexed by $\alpha|_r$. In this factor use ordinary $d\times d$ matrix units repeated diagonally $r!/d$ times. Act by identity on the other tensor factors and by zero on the remainder. Use identical operators on all 168 components. Early stages where $r<d$ may be ignored.

At every sufficiently late stage the matrix-unit products hold exactly. The diagonal sum misses normalized rank less than $D_r/2^N\le2^{-N/2}$. Thus for each $(\alpha,d)$ these sequences give **unital** matrix units in the same arithmetic graph algebra. For any distinct $\alpha,\beta$, their prefixes are distinct at every sufficiently large $N$. Hence the two families commute in that algebra, for every pair of fixed sizes. We require no commutation for different sizes at the same index.

All these operators commute with every original block shear, every additional block shear, the all-slot shear and ordinary constants. They preserve all old labels by inclusion. Indeed an arbitrary map on the reserved slots changes the normalized score by at most $2N\|w\|_1/\sqrt{2N^4}$ in the adapted basis of a fixed weight $w$. This tends to zero, so the limiting cut is preserved by inclusion by the vanishing strip bound. Constant cuts are immediate. The property passes to old rational constructions by linearity and to limits by continuity of images. No simultaneous estimate over uncountably many matrix entries is required. Each algebra equality is an equality in the given arithmetic graph ring.

The prefix used here chooses only a multiplicity factor. It never changes the slot block on which an original $V_\omega$ acts.

## 2. Adjoining algebraic elements one at a time

Let $F_0$ be the represented $k(X)$ or $K(X)$, possibly with the second family of independent blocks included. Every nonzero polynomial over $K$ in a finite sublist of these variables is a unit by [the block estimate](../gaussian-shear-rank/README.md#6-simultaneous-extension-to-many-independent-scalars). All the blocks used in a fixed test are eventually distinct and the remaining block for the all-slot variable has growing size. Thus the initial field is represented faithfully, and it commutes with all the matrix units.

More generally any represented commutative field $F_0$ of size at most continuum with these commutation and preservation properties can be extended by any algebraic extension $E/F_0$ of size at most continuum. Well-order the elements to be adjoined and preassign a distinct infinite binary string to each step. At a successor step suppose the current field $F$ has been represented and commutes with the matrix units at all unused indices. If the next element has degree $d$ over $F$, use its assigned index $\alpha$. With $e_{ij}$ the corresponding matrix units, the map
$$
          M_d(F)\longrightarrow\operatorname{End}_{\mathbb Q}(W),
               \qquad (a_{ij})\longmapsto\sum_{ij} a_{ij}e_{ij}
$$
is a unital algebra homomorphism extending the given field action on scalar matrices. The regular multiplication representation of the simple field extension into $M_d(F)$ gives the desired extension, injective because it is unital on a field. Its operators and their inverses preserve all old labels by inclusion, hence setwise. All have arithmetic graphs, commute with the frame permutations, and commute with the units at every unused index, by the induction hypothesis and Section 1.

At a limit ordinal take the union of the compatible embeddings. Every field identity and commutation with any unused matrix unit is already valid at some earlier step. Applying this construction to an algebraic closure proves the first assertion. Its cardinality is at most continuum by counting polynomials and their finite root sets. The procedure never needs a rank limit over a transfinite family of operators, nor an uncountable saturation hypothesis.

## 3. Prescribed exchange

Extend the prescribed independent family to a transcendence basis of $K/k$. Send every remaining basis element into the second family of blocks from Section 1 using an injection. There is room for continuum many such choices even if all original block operators were prescribed. Write $X'$ for the resulting list of images. They are algebraically independent over $M_K$ and every nonzero polynomial over $M_K$ in them acts invertibly.

Represent an algebraic closure $E$ of $k(X')$ by Section 2. The basis assignment extends over $k$ to an embedding of $K$ into $E$ by adjoining roots of minimal polynomials. As in [the tensor argument](ARITHMETIC-LIFT.md#4-independence-over-the-whole-ordinary-field), $E\otimes_k K$ is a domain since $k$ is relatively algebraically closed in $K$ in characteristic zero. Localizing at the nonzero polynomials in $K[X']$ gives the field $E\otimes_{k(X')}K(X')$, a domain algebraic over a field. The product action extends to this localization, since the ordinary constants commute with every arithmetic graph and the denominators are units. It is injective and all nonzero elements are units.

Restricting this statement to the two copies of $K$ proves the tensor and intersection assertions. The flip on their joint fraction field induces the stated involution by [the arithmetic exchange argument](ARITHMETIC-LIFT.md#5-the-embedding-and-exchange). All the individual arithmetic graphs in Section 2 are built identically across the components, so the same componentwise argument applies. The involution itself cannot preserve the full arithmetic table whenever a noncentral shear is prescribed.

## 4. A self-adjoint variant

Write $z$ for the old positive-total projection, so $z^*=1-z$. Taking the algebraic closure of $k(X)$ above, the embedding $a\mapsto za+(1-z)a^*$ gives a pointwise self-adjoint field by [the adjoint argument](ARITHMETIC-LIFT.md#6-a-stable-copy-for-the-exterior-adjoint). Each $T\in X$ satisfies $T^*=T^{-1}$ by the determinant-one slot pairing. Hence this single self-adjoint field contains **all** the operators $T+T^{-1}$ for $T\in X$. They are jointly algebraically independent over $M_K$, since every $T$ is algebraic of degree at most two over its corresponding sum and the original finite sublists are independent. The same proof applies with the additional block list.

One may consequently match any independent family of ordinary scalars to any prescribed distinct members of this list of symmetric sums, inside one self-adjoint copy of $K$. Use the relative algebraic closure of the corresponding rational function field in the self-adjoint field and apply Section 3. The joint field then has pointwise trivial adjoint because both copies are fixed and commute, so its exchange preserves the exterior duality on the generated joint diagram by the rational operation rules.

The [Lean verification](formal/README.md) checks the general extension step, including maximality, from the stated supply of commuting matrix units. For the application choose the subring generated by the initial action and all supplied units. It acts identically on all frame components. The construction of these systems on the original tensor slots, the independence argument and the exchange are written proofs.
