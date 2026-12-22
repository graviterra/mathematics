# No fixed matrix size suffices for an individual operator

**Graviterra · Gaussian flags and reconstruction · Written proofs**

Let $W$ be the original complete Gaussian realization, $D$ the completed old diagram, $A$ its distinguished graph algebra and $G_D$ the automorphisms preserving every old label on tuples. A matrix difference $T^{(m)}-a$ acts on columns in $W^m$, with $T$ acting on each entry and $a\in M_m(A)$.

**Strict hierarchy theorem.** For **each** integer $k\ge1$ there is an operator $T\in G_D$ for which
$$
 \begin{aligned}
        &T^{(m)}-a\text{ is bijective for all }m\le k
                                        \text{ and }a\in M_m(A),\\
        &T^{(k+1)}-S\text{ has nonzero kernel for some }
                                      S\in \mathrm{GL}_{k+1}(A).
 \end{aligned}                                                     \tag{1}
$$
One can require every matrix difference to be surjective in (1). Alternatively all matrix differences can be injective, with the first failure of surjectivity at size $k+1$. In either case there are $2^{\mathfrak c}$ conjugacy classes even with $\mathfrak c$ independent free $A[t]$-cyclic submodules, where $\mathfrak c=2^{\aleph_0}$.

In particular every unary resolvent can exist while a two-slot test already distinguishes the operator from the shear. This answers the question about the **specified operator** in the [finite rank criterion](FINITE-RESOLVENT.md). The [existence theorem](UNARY.md) still uses only unary differences and will be used in the proof.

The key is a distinguished invertible matrix whose only invariant old subspaces are the old central parts. We prove a quantitative version, using the separability of the old label metric. All invariant subspace assertions below are about the distinguished Gaussian labels.

## 1. A finite estimate for cyclic permutations

Use the unnormalized rank in arity $m$, so $r(W^m)=m$. Write $\rho(P,Q)=r(P+Q)-r(P\cap Q)$ and
$$
    d(P)=\inf_z\rho(P,zW^m)=\int_X\min(f,m-f)\,d\mu ,
                         \qquad f(x)=r_x(P).
$$
Here $z$ ranges over central event projections on the chamber $X$. The formula follows by choosing the nearer of zero and full on each event. In particular $d$ is 1-Lipschitz, and $d(P)=0$ precisely on the central parts.

Use [old profile comparison](COMPLEMENTS.md) to identify $W^m$ with $E^h$ for some distinguished summand $E$ of constant local rank $m/h$, with $h$ even. For an old unit $C$ on $E$ let $S_C$ move each slot forward by one and return the last to the first by $C$. Call a map on $E$ a cycle of length $L$ if it is a cyclic permutation of $L$ isomorphic old pieces in old coordinates. Every piece then has constant local rank $m/(hL)$. For any even $L\ge2$ put
$$
       \delta=\sup_{C\text{ a cycle of length }L}
                    \max_{1\le j\le h}\rho(P,S_C^jP).
$$

**Estimate.** For every old $P\subseteq E^h$,
$$
                        d(P)\le250\delta+10m/L .                    \tag{2}
$$

### Approximating by a relation on the slot indices

Let $\mathcal A$ be the algebra of old maps on $E$, acting diagonally on $E^h$. Every old involution $J$ on $E$ is a product of two cycles of length $L$. Split its two eigenspaces into $L$ isomorphic pieces each, and let $C$ cycle both lists. Then $C^{-1}$ is a cycle and $JC$ is also a cycle, since the alternating sign on the second list can be removed by a change of signs at alternating positions for even $L$. Now $J=(JC)C^{-1}$. This also handles a zero eigenspace.

As $S_C^h$ acts diagonally by $C$, every such involution moves $P$ by at most $2\delta$. For $a\in\mathcal A$ write
$$
                         u(a)=r(P+aP)-r(P).
$$
We have $u(J)\le\delta$, and $u(a+b),u(ab)\le u(a)+u(b)$. For products, compare $P+abP$ with $P+a(P+bP)$ and use that applying a map cannot increase the gain from enlarging $P$ to $P+bP$. Also $u(-a)=u(a)$.

Split $E$ into two equivalent summands. Each single off-diagonal block is a difference of two involutions, by subtracting $\operatorname{diag}(1,-1)$ from the same matrix with that block inserted. Each single diagonal block is a product of two off-diagonal ones. Thus $u(a)\le12\delta$ for every old $a$ on $E$.

There exists an old $Y$ invariant under all diagonal $\mathcal A$ with
$$
                          \rho(Y,P)\le24\delta .                   \tag{3}
$$
Indeed minimize
$$
     r(Z)+2\sup_{a\in\mathcal A}\big(r(Z+aP)-r(Z)\big).
$$
As in [the submodular minimization argument](COMPLEMENTS.md#3-moving-a-subspace-off-another), the objective is continuous and submodular. For the supremum use simultaneous approximation by rational pencils in the linear space of diagonal maps, applied to the maps on $P$ into the indicated quotients. A largest minimizer exists by summing the errors of successive near-minimizers and taking tail joins. The objective is invariant under diagonal units, so they fix that minimizer. The involution decomposition makes it invariant under the algebra. Taking $a=1$ shows the objective at $Y$ is at least $r(P)+\rho(Y,P)$, and its value at $P$ is at most $r(P)+24\delta$.

Such a $Y$ is a measurable pasting of coefficient subspaces of $B^h$ on the slot indices, where $B$ is the old constant field. Here is the reduction from a corner to the [invariant relation result](ALGEBRAIC.md#2-a-rank-bound-valid-over-the-whole-chamber). Regard $E$ as the image of a projection $e$ on $W^m$ and form in $(W^m)^h$ the join of $aY$ for all $a\in M_m(A)$ acting diagonally. This is invariant under all such maps, by preimages or rank continuity. Matrix units therefore make it the product of $m$ copies of a single $A$-invariant relation in $W^h$, which has the stated coefficient description by [the local and measurable coefficient argument](GAP.md#2-old-invariant-relations-are-ordinary-coefficient-subspaces) and ALGEBRAIC.md §2. Applying $e$ to all slots gives back $Y$, since every $eae$ preserves $Y$. Old maps commute with $B$, so the coefficient description passes to $E^h$.

### Comparing the return maps

For $q\in\{1,-1\}$ put $S_q=S_{q1_E}$. For a relation $Y$ of the preceding coefficient form and $1\le j\le h$,
$$
               \rho(Y,S_q^jY)\le\rho(Y,S_C^jY)+2m/L               \tag{4}
$$
for **any** cycle $C$ of length $L$. To verify it, work on a part with fixed coefficient subspace $F\le B^h$. The map $F\to B^h/F$ induced by the $j$th power of the slot shift with return $z$ is a pencil $M(z)$ over $B$, since every position crosses the return at most once. The left side in local ranks is $2(m/h)\operatorname{rank}_B M(q)$. On $L$ copies the corresponding expression is $2(m/(hL))\operatorname{rank}_B M(C_L)$, where $C_L$ is the ordinary length-$L$ cyclic permutation matrix. This uses the old decomposition realizing $C$, whose maps commute with coefficients from $B$.

Multiplication by $M(z)$ on lists of polynomials of degree below $L$ has rank at least $L\operatorname{rank}_B M(q)$. Use powers of $z-q$ and the triangular blocks with diagonal $M(q)$. Reduction of the output modulo $z^L-1$ loses at most $h$ dimensions, since the output has degree at most $L$. This reduction gives exactly $M(C_L)$. Integrating proves (4).

By (3) and (4) we have
$$
           \rho(Y,S_q^jY)\le49\delta+2m/L=:\eta .
$$
There is a coefficient relation $Y'$ invariant under the ordinary cyclic permutation $S_1$, with $\rho(Y',Y)\le2\eta$. Indeed minimize the mean distance to $S_1^jY$ over one period. Distance to a fixed subspace is submodular by the rank formula for intersection, so there is a largest minimizer. It is invariant under $S_1$ and under diagonal units on $E$, which commute with $S_1$ and preserve $Y$. It is therefore a coefficient relation. Its average distance is at most the average for $Y$, which is at most $\eta$. The triangle inequality averaged over the period gives the stated bound.

### A half-period sign change

For an ordinary cyclically invariant subspace $F'\le B^h$ of dimension $b$, projection onto any $j$ consecutive coordinates has rank $\min(j,b)$. Indeed identify it with an ideal in $B[z]/(z^h-1)$ generated by a monic divisor of degree $h-b$. Its constant coefficient is nonzero, so its first $b$ shifts project to a triangular basis on the first $b$ coordinates. Cyclicity gives the rest, including the trivial zero and full cases.

The map $S_{-1}^{h/2}S_1^{-h/2}$ changes signs on the first half of the slots. The sum of $F'$ with its sign-changed copy is the sum of its two projections to the halves, by adding and subtracting corresponding vectors. Its dimension is $2\min(h/2,b)$. Consequently
$$
           2d(Y')=\rho(Y',S_{-1}^{h/2}Y')\le5\eta .
$$
The equality uses cyclic invariance and integrates the coefficient calculation. The inequality follows from $\rho(Y',Y)\le2\eta$. Finally
$$
                  d(P)\le24\delta+2\eta+5\eta/2
                           \le250\delta+10m/L ,
$$
as asserted.

## 2. A single old matrix with only central invariant subspaces

In every arity $m$ there exists $S\in\mathrm{GL}_m(A)$ with
$$
                 \sup_{j\ge1}\rho(P,S^j P)\ge d(P)/500
                              \qquad(P\in D_m).                   \tag{5}
$$
In particular $SP\subseteq P$ forces $P$ to be a central part, since equality then follows from equal ranks.

Take a countable dense list of old labels $P$ in this arity. Start with an ordinary cycle of even height $h$, on blocks of constant local rank $m/h$. At each step write the current cycle on $E^h$ with identity return. For the next $P$ with $d(P)>0$, choose an even $L$ so large that $m/L<d(P)/4000$. By (2) there is a cycle $C$ of length $L$ on $E$ and $1\le j\le h$ with
$$
                        \rho(P,S_C^j P)>d(P)/300 .
$$
Replace the current cycle by $S_C$. It is a cycle of height $hL$, since the return cycles the $L$ pieces in each slot. The change is confined to the last old slot, with operator rank cost at most $m/h$. For a test with $d(P)=0$ use any even refinement.

The changes are summable because the heights at least double. The inverses converge too by the difference-of-inverses identity. After the chosen refinement, all future changes together have rank cost at most $2m/(hL)$. Consequently the $j$th powers at the chosen step and at the limit differ in rank by at most $2jm/(hL)\le2m/L$. Images of $P$ under these two powers have distance at most twice that rank, by their agreement on the intersection with the kernel of the difference. The movement left in the limit is therefore at least $d(P)/500$. Finally the supremum on the left of (5) is 2-Lipschitz in $P$, since each power is an isometry on labels. Density proves (5) for all $P$.

## 3. A finite module with no small invariant summand

Set $m=k+1$ and take $S$ from (5). Give the left row module $X=A^{1\times m}$ the operator $T:x\mapsto xS$. This is $A$-linear. Every closed $A$-submodule is the image of right multiplication by an idempotent $p\in M_m(A)$, by [closed splitting](MODULES.md#4-splitting-and-the-endomorphism-algebra). If it is invariant under $T$, then $pS(1-p)=0$. Thus $S$ preserves the old column label $\ker p$. By (5) this is a central part, so $p$ has local rank either zero or $m$ almost everywhere. In particular every nonzero closed invariant submodule has local dimension $m$ on a positive event. No such module can be generated by $k$ elements.

For any complete $A$-module system $(V,T)$ and integer $k$, injectivity of the differences in (1) through size $k$ is equivalent to absence of a nonzero invariant $A$-submodule generated by at most $k$ vectors. A kernel column generates such a submodule. Conversely the images of a generating list can be expressed by a matrix on that list. The preceding $X$ therefore has injectivity through size $k$. Its row basis, stacked as a column of $m$ vectors, belongs to the kernel of $T^{(m)}-S$.

## 4. Injectivity and surjectivity can fail separately

In the first family of examples all matrix differences are surjective, and the first kernel failure occurs at $m=k+1$. In the second family all matrix differences are injective, and the first surjectivity failure occurs at $m$. Both families occur on the given original space.

For the first family put $R=A[t]$ with the variable acting by $T$ and take an injective essential extension $E$ of $X$ over $R$ as in [the controlled injective-envelope construction](RESOLVENT-ORBIT.md#5-even-injectivity-over-the-polynomial-ring-can-be-imposed). The construction works here with the bound $k$ on the number of generators. To recall the argument, in any algebraic essential extension the vectors of old seminorm zero form an $R$-submodule missing $X$, hence vanish. Completing such an extension in the old metric keeps it essential. Indeed for any nonzero vector $x$ in the completion, choose an earlier vector $w$ with $|w-x|<|x|$ and an old idempotent $p$ of rank below $|x|$ fixing $w-x$. Then $0\ne (1-p)x=(1-p)w$. To extend a prescribed homomorphism $f:I\to H$ on a countably generated left ideal at any stage $H$, adjoin one vector by taking
$$
                (H\oplus R)/\{(-f(a),a):a\in I\}.
$$
Factor out a maximal submodule disjoint from $H$ and complete. Iterate over all such requests in $\omega_1$ rounds. This keeps size at most continuum and gives injectivity by [the countable ideal test](INJECTIVE.md). These steps use only old separation and completeness of the initial $X$.

A nonzero invariant submodule of $E$ generated by at most $k$ elements would meet $X$ nontrivially by essentiality. The intersection is closed, hence also generated by at most $k$ elements by projecting the generating list along an old closed splitting. This contradicts Section 3. Thus injectivity persists through size $k$. Its failure at $m$ persists by the original kernel column.

For every $b$ and $a\in M_b(A)$ the rows of $tI-a$ freely generate their span over $R$ by their leading terms. Assign arbitrary images in $E$ to these rows and extend the resulting homomorphism to the free row module by injectivity. The images of the standard basis solve the prescribed equation. This proves surjectivity in all sizes. Since $E$ contains $X$, it is old-faithful. By [the unary existence theorem](UNARY.md) its complete old realization is isomorphic to $W$, allowing transport of the operator in (1) to that space.

For the second family choose a surjection of $R$-modules
$$
                            f:W_U\longrightarrow E ,
$$
where $U$ is the original shear. The [shear module](INJECTIVE.md#3-the-envelope-and-its-uniqueness) has $\mathfrak c$ independent free generators. Use half of them to cover the underlying set of $E$, send the remaining $\mathfrak c$ to zero, and extend from the free sum using injectivity of $E$. The kernel $H$ is old-closed by $A$-linearity and old-faithful by the reserved generators. On $H$ all matrix differences are injective, since they are bijective on $W_U$. Up to size $k$ the unique solution upstairs to a right-hand side in $H$ belongs to $H$, by projecting to $E$ and using injectivity there. At size $m$ lift a nonzero vector of $\ker(T^{(m)}-S)$ on $E$ to a tuple $w$ upstairs. Then $(U^{(m)}-S)w$ belongs to $H^m$, yet its unique preimage $w$ is outside $H^m$. The same unary theorem realizes the restricted action on the original old space.

## 5. The maximum number of examples at each threshold

Both families in Section 4 have $2^{\mathfrak c}$ distinct conjugacy classes even if we additionally require $\mathfrak c$ independent free $R$-cyclics. Here are details ensuring that the examples remain distinguishable.

Every vector in $E$ has zero limiting orbit growth in the terminology of [the growth theorem](RESOLVENT-ORBIT.md). Indeed this holds in $X$ since it has finite old dimension, and passes to essential extensions by Section 5 of that note. Take the pairwise nonisomorphic modules $S_F$ of [the maximum-cardinality construction](RESOLVENT-DEFECT.md#1-a-family-of-pairwise-incomparable-growth-rates), indexed by the nonempty subsets $F$ of a set of cardinality $\mathfrak c$. Each $S_F$ is injective, has zero limiting growth throughout, and has every matrix difference bijective. Put $E_F=E\oplus S_F$.

The $E_F$ are pairwise nonisomorphic. In each, the sum of all invariant submodules finitely generated over $A$ is contained in the first summand, because their projections to $S_F$ vanish. The sum contains $X$, so is essential in the first summand. An isomorphism $E_F\to E_{F'}$ must match these sums. Its restriction to the first summand followed by projection onto the first target summand is injective by essentiality, and its image splits by injectivity of $E$. The complement is zero by essentiality in the target. Thus the image of the first summand is a graph over the first target summand. Passing to the quotient by that graph identifies $S_F$ with $S_{F'}$, as required.

For the first family use $W_U\oplus E_F$. The submodule of vectors of zero limiting growth is exactly $E_F$, since every nonzero vector on the shear summand has positive growth. For the second family replace $E$ by $E_F$ in the surjection of Section 4. Its kernel is essential in $W_U$, since any nonzero submodule missing the kernel would embed in $E_F$, preserving the old orbit dimensions and contradicting zero growth there. Thus $W_U$ is the injective envelope of that kernel. Isomorphic kernels would give isomorphic quotients by extension of the isomorphism between the essential submodules to their injective envelopes. This recovers $E_F$ and proves the cardinal assertion for both families. The number is maximal because $|W|=\mathfrak c$.
