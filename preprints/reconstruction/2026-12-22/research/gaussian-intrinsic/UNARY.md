# Unary resolvents suffice, and a failed resolvent has continuum defect

**Graviterra · Gaussian flags · Written proof**

Keep $D,A,V$ and the binary shift $S\in A$ of [the resolvent theorem](RESOLVENT.md). The test in that theorem can be reduced to ordinary operators on the unary space, excluding every higher matrix size.

**Theorem.** Let $U$ be an $A$-linear endomorphism on a faithful complete realization. Suppose
$$
        U-a\text{ is injective for every }a\in A,
                  \qquad U-S\text{ is surjective}.                        \tag{1}
$$
Then every positive central restriction of $V$ has density at least continuum. For $|V|\le\mathfrak c$, existence of such a $U$ is therefore equivalent to isomorphism to the original complete model. Equivalently it suffices to ask that $U-a$ be bijective for every $a\in A$.

Indeed the original model has the stronger generic rank law, and the classification gives the isomorphism from the density condition. It remains to prove the density conclusion. We use the [complement theorem](COMPLEMENTS.md), [cyclic splitting](MODULES.md) and [multiplicity classification](MULTIPLICITY.md) as in the resolvent theorem.

## 1. Shorter towers from smaller generators

Choose the binary shift once globally. Work on any nonzero central part, normalizing the ranks there and restricting that same shift. The hypotheses restrict to this part by extending old operators by zero and using commutation with the central projection. There is no nonzero cyclic submodule $Ax$ invariant under $U$, since $Ux=ax$ for some $a$ would contradict (1).

Fix a dyadic positive integer $n$. Choose a generator $x$ whose cyclic module has local rank $e_0$ with
$$
                       0<e_0\le1/(2n)
                              \quad\text{almost everywhere}.
$$
To do this take countably many cyclic summands whose central supports cover the part. They exist by faithfulness and the finite measure, taking finite unions tending to the supremal mass. On disjoint pieces of this cover split off a positive subprofile at most $1/(2n)$ and paste the generators. The choice of $x$ is allowed to vary with $n$.

Put $H_j=\sum_{0\le i<j}AU^i x$ and write $F_j$ for a complementary summand of $H_j$ in $H_{j+1}$, of profile $e_j$. The successive quotient maps induced by $U$ are surjective, so $e_j$ decreases. We no longer need the sum of the $e_j$ to be infinite. We have
$$
                           \sum_{j\ge0}e_j>1
                                  \quad\text{almost everywhere}.          \tag{2}
$$
Otherwise on a positive event the closed sum of the $F_j$ is nonzero and has total profile at most one. By the countable regrouping argument in the multiplicity theorem it is a single cyclic module there. It is invariant under $U$ by continuity and central commutation, a contradiction.

The first group of $n$ layers has sum at most $n e_0$, and each subsequent group has sum at most $n$ times the last entry of the preceding group. Therefore
$$
             1<\sum_{j\ge0}e_j\le n e_0+
                        n\sum_{k\ge1}e_{kn-1},\qquad
                    \sum_{k\ge1}e_{kn-1}>1/(2n).
$$
In the tower argument of [Section 2 of the resolvent theorem](RESOLVENT.md#2-orbits-with-arbitrarily-large-independent-pieces) truncate the last-layer profiles at $1/(2n)$ instead of $1/n$. More explicitly, for $j=0,n,2n,\ldots$ take a section of the surjection $F_j\to H_{j+n}/H_{j+n-1}$ induced by $U^{n-1}$. Select pieces of these sections whose cumulative profile is $1/(2n)$. Their first $n$ iterates are independent by strictly increasing highest nonzero layers. Independence persists under completion by the isometry of injective module maps.

Thus, for a projection $p$ of constant local rank $1/(2n)$ there exists $w=pw$ such that
$$
          (Ap)^n\longrightarrow V,\qquad
         (b_0,\ldots,b_{n-1})\longmapsto\sum_i b_iU^i w
$$
is injective. Take $p$ to be the first residue projection at level $2n$ of the binary shift. The $n$ images $S^i pV$, $0\le i<n$, are independent and their sum has rank $1/2$. It follows that
$$
               y_n=\sum_{i=0}^{n-1} S^{n-1-i}U^i w
                    \quad\text{has support rank exactly }1/2 .
$$
Indeed $a y_n=0$ if and only if $a$ kills these $n$ images. This identifies the support by using projections off subspaces. On the other hand
$$
                   (U-S)y_n=U^n w-S^n w,\qquad
                         |(U-S)y_n|\le1/n .
$$
Thus the continuous additive bijection $U-S$ has a discontinuous inverse. Apply the [metric group lemma](RESOLVENT.md#1-a-density-lemma-for-metric-groups) to obtain the density assertion.

### Finite choice of sections for the kernel proof

The countable choice in the last step has a finite substitute. Start with $0<e_0\le 1/(4n)$ instead. The bound now gives
$
                        n\sum_{j\ge1}e_{jn-1}>3/4
$
almost everywhere. The increasing events where the first $k$ terms already suffice cover up to a null set. Choose $k$ so one such event $E$ has normalized measure $q\ge3/4$. Inside the first residue projection at level $n$ take $p$ with profile $\mathbf1_E/(2nq)$. This is at most $2/(3n)$ on $E$. It is available by [profile comparison](COMPLEMENTS.md#5-passing-to-the-whole-chamber) and fits into the first $k$ last-layer profiles on $E$.

Use an isomorphism $\Phi:Ap\longrightarrow\bigoplus_{j<k}C_j$ onto the selected sections, and take $w_j=\Phi_j(p)$. Then $p w_j=w_j$ for all $j$. If $a$ kills them all then $\Phi(ap)=0$, so $ap=0$. The vector $w=\sum_{j<k}w_j$ has the required independent iterates by the same highest-layer argument. The $n$ shifted images of $p$ lie in disjoint residue spaces and have total rank $n r(p)=1/2$. Thus all estimates above hold with the same constants.

The [Lean proof](formal/TetraStereo/Gaussian/ScalarBlocks.lean) checks the pointwise estimate and derives the density bound from such finite sections, their support bounds and the bijectivity of the one difference. The measurable comparison producing the sections and the passage from absence of an invariant cyclic submodule to (2) are written arguments.

## 2. A dichotomy for defects

For any rational linear map commuting with the whole center, its kernel and its algebraic cokernel each have rational dimension either zero or at least $\mathfrak c$. In particular this applies to every $U-a$ above, regardless of (1). The cokernel here does not involve closing the image.

In fact each defect is a module over $R=L^0(X,\mu;\mathbb Q)$, using the diffuse Gaussian chamber. A nonzero vector in any unital $R$-module gives a cyclic submodule $R/I$ for a proper ideal $I$. Extend $I$ to a maximal ideal $M$. Then $R/M$ has cardinality at least continuum. Here are details that do not assume evaluation at an individual chamber point.

Each event idempotent maps to zero or one in the quotient field. Start from the whole chamber and successively choose a half of the current event whose idempotent maps to one, possible by nonatomicity and additivity. The descending events $E_j$ have null intersection. Let $h$ be the measurable integer-valued function equal almost everywhere to the largest $j$ with membership in $E_j$, starting with $E_0=X$. For distinct $s,t\in(0,1)$, the functions $\lfloor s h\rfloor,\lfloor t h\rfloor$ differ everywhere on some $E_j$ modulo null sets. Their difference is invertible on that event and hence has nonzero image in $R/M$. This gives the required cardinality, and rational dimension at least continuum because $\mathbb Q$ is countable. The same lower bound passes to $R/I$.

In particular on any nonzero central part of density less than continuum, if all unary differences $U-a$ are injective then the cokernel of $U-S$ on that part has dimension at least continuum. With the original size bound the dimension equals continuum. A small nonzero defect cannot occur.

## 3. Localizing the family of tested old operators

For any fixed $\epsilon>0$, it even suffices to ask that $U$ be injective and $U-u$ be bijective for every old unit $u$ with $r(u-I)<\epsilon$. Indeed every old unit can be tested by partitioning the chamber into finitely many events of mass below $\epsilon$, replacing the unit by the identity outside each chosen event, and combining the bijections on the respective parts. In particular this tests $S$.

If $Ux=ax$ for some $x\ne0$ and arbitrary $a\in A$, injectivity and $A$-linearity of $U$ imply equality of the old supports of $Ux$ and $x$: their annihilators coincide. An old operator takes support onto support by distinguished images and preimages. Therefore $a$ maps $P=\sigma(x)$ onto $P$, and is injective on $P$ by rank-nullity. Extending this automorphism by the identity on a distinguished complement gives an old unit $u$ with $Ux=ux$, a contradiction. This establishes (1). Conversely the original generic operator satisfies all the localized tests.
