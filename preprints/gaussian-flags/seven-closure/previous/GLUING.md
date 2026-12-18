# The seventh reading as one commutation test

**Written equivalence for the equivariant problem.** The symmetries below allow one to start with the three readings of a plane and one independent spectator. No candidate flags for the remaining three positive readings have to be supplied. Under the initial conditions, one scalar test decides whether the given changes of coordinates extend this data to all seven readings. The same test controls all signed chains in the limit.

The initial conditions include actual symmetries of the rank geometry. They are stronger than merely having independent scalar scores. We show separately that these preliminary conditions are jointly attainable over the rationals.

## Initial data

Use bit units. Work on a rational mass-one rank geometry with the flag operations in the [operations proof](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/absolute-independence/REDUCTION.md). Write $P,Q,R$ for the positive axes, and $H_+,H_-$ for the positive and negative full flags. Require the following.

1. A model on the plane of $P,Q,D$ with independent spectator $R$. For any two of $P,Q,D$ together with $R$ the three scores have a product splitting by independent standard normals. In these coordinates $H_\pm$ have scores $\pm(a+b+c)$, and the three ways to sum two different plane points agree. This splitting assertion for continuous scores means product ranks for finite rectangular grids, with the score combinations obtained by rounding in mean square. Include the negative singleton signs on these frames. Impose exact matrix independence (A2) for the whole plane, including its signed chains, against $R$ with both signs. Require also disjoint independence of the two singleton factors within the plane.
2. Rank-preserving invertible changes $S,T$ implement all permutations of the three axes with $S$ interchanging $P,Q$ and $T$ interchanging $Q,R$. They are involutions with $STS=TST$.
3. A rank-preserving involution $X$ interchanges $P,D$ and fixes $Q,R$. Require $SXS=XSX$. All three changes preserve both $H_+$ and $H_-$. Put $E=TD,F=SE$ and require $XF=F$.

The changes must commute with the rational matrix operations on the spaces being transported. They can act on subspaces directly. The same statement works with equalities on the transported flags and their constructions. Products act from right to left.

## One test

Set $G=XE=XTXP$. The last compatibility is
$$
             \boxed{TG=G}.
$$
Equivalently the two moves $X$ and $TXT$ commute **on $P$**. There is no requirement that the two maps commute everywhere. In scalar form the test is $\langle TG,G\rangle=1$, since both squared norms are one. Half the squared distance is the shortfall from one.

Here is the full table, with unlisted entries fixed.

| Change | Interchanges of readings |
|---|---|
| $S$ | $P,Q$ and $E,F$ |
| $T$ | $Q,R$ and $D,E$ |
| $X$ | $P,D$ and $E,G$ |

Indeed $SD=D$ follows by applying $SXS=XSX$ to $Q$. Also $TF=F$ by the other braid. Since $XF=F$,
$$
 SG=SXE=SXSF=XSXF=XSF=G.
$$
Thus the displayed test is exactly the one entry left to check. [Lean](lean/TetraStereo/Combinatorics/SevenTransport.lean) verifies the table and the commutation equivalence using only the stated action identities.

Assign the labels $p,q,r,p+q,p+r,q+r,p+q+r$ in order to $P,Q,R,D,E,F,G$. The table is the action of the two adjacent swaps and the shear $p\mapsto p+q$. They generate every binary basis change by elimination. Words representing the same binary change agree on all seven flags, both full flags and every construction from them, by functoriality. This need not imply equality on an unrelated ambient space.

## Why this carries the whole independence axiom

Every plane and complementary singleton together are the image of the initial plane and spectator by some word. All three pair sums on every line therefore agree. Each basis has the original product splitting and the same two total flags. The negative singleton indexed by a nonzero dual reading $u$ is recovered as
$$
 N_u=H_-\boxplus (P_i\boxplus P_j),
$$
where $i,j$ span its kernel. The expression is independent of the chosen pair because of the common line sum. In a basis completing $i,j$ it has the negative of the third score. Consequently the recovered negative singleton agrees with the original one whenever that one was specified.

For each real weighted chain choose an adapted basis. Above time zero write the score as a positive combination of the sums for the surviving flats. Below zero use sums of negative labels on their annihilators. These sums are intrinsic too. For example two dual labels vanishing on the same positive point have sum $H_-\boxplus P_i$ when $i$ is that point, by completing in the dual basis. The three-negative total is $H_-$. All additions for the chain take place in one splitting. This proves independence from the choice of adapted basis. Two chains with a common refinement on their support now have the required Gaussian covariance by taking one such basis on that support and inserting zeros elsewhere.

Every matrix construction on a plane and every one on its outsider are therefore carried together from the seed by a single word. The normalized rank of their box product and both individual ranks are preserved. This proves **exact (A2)**, including smaller disjoint blocks by enlarging one to the complement. At no point do pairwise score tests replace the construction-level product law. Equivariance holds on the generated system. Gaussianity for pairs without a common refinement is a separate question if absent in the original ambient data.

Conversely, a solution equivariant under the binary basis group gives this seed by restriction, taking $S,T,X$ to be the indicated group elements. The shear fixes $q+r$ and takes $p+r$ to $p+q+r$, which $T$ fixes. Thus the test is necessary for the given equivariant extension as well as sufficient. One can work directly in the rank limit of finite seeds. For standard-normal limiting scores with convergent second moments, a shortfall tending to zero identifies the two limiting flags at every threshold by mean-square approximation and continuity of the Gaussian law.

## A seed passing everything before the last test

Take a three-dimensional rational space with basis $p,q,r$. Use the permutation action for $S,T$ and take
$$
 Xp=-p-q,\qquad Xq=q,\qquad Xr=r .
$$
The three vectors $p,q,-p-q$ are permuted by $S,X$ as the two adjacent transpositions, so the braid holds. Use the full exterior algebra. A point is the sign flag with high half the multiples of that vector under exterior multiplication. The total flags count twice the monomial degree minus three and its negative. The plane of $p,q$ is a tensor factor separate from the exterior algebra on $r$. Any two of $p,q,-p-q$ give a basis of the first factor. This realizes exact disjoint independence on the seed, with all signs, even at finite size. Tensor copies with normalized score sums give the Gaussian laws by the ordinary multivariate central limit theorem. The three changes act on each factor and pass to the rank limit.

Here $E$ and $F$ are represented by $p+r$ and $q+r$, respectively. Thus $XF=F$. But $G$ and $TG$ are the flags of
$$
           -p-q+r,\qquad -p+q-r .
$$
These are independent directions over the rationals. In a common basis the inclusion signs are independent, so their covariance is zero at every tensor size and in the Gaussian limit. The scalar shortfall is exactly **one**. In characteristic two the two directions coincide. This is a control on the gluing test, not a seven-reading rational construction.

The [separation proof](SEPARATION.md) supplies a second design constraint. In any successful assembly the canonical positive and negative implementations of the same change must stay apart in normalized rank, even at arbitrarily fine resolution. Matching the transported cuts is compatible with a large discrepancy between the maps that transport them.

## What a search must measure

Write $\delta=1-\langle G,TG\rangle$. In a finite version of the seed with a common centered variance-one score law, the same action calculation shows that $\delta=0$ would give independent frame splittings and exact line sums on seven flags. This contradicts the [first-layer argument](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/nested-geometry/LAYER.md). In dimension $n$ with minimum spacing $\gamma$ between distinct scores of one axis, a common splitting of $G,TG$ must therefore contain at least one disagreement of size at least $\gamma$. In particular
$$
                   \delta\ge\gamma^2/(2n).
$$
The bound may vanish as the grades grow finer. The exact search question for this route is whether the infimum of $\delta$ over rational finite seeds with linear changes of coordinates and a plane–spectator tensor factorization is zero. A sequence realizing infimum zero would suffice. Replicate each seed in a large tensor power with inverse square-root normalization to Gaussianize its scores, provided the seed uses an actual plane–spectator tensor factorization that survives replication. For a factorization the two subspaces defining a plane construction and a spectator construction remain in their own factors, so (A2) is retained. Use independent sums in a common two-flag splitting for $G,TG$. Replication leaves their covariance unchanged. A diagonal choice of replication count gives convergence of both the frame laws and the law of this pair to the corresponding Gaussians. The existence of a general equivariant rank geometry does not by itself imply finite approximability of this kind.

There is also a one-cut diagnostic **when the pair $G,TG$ has a joint Gaussian law**. Let $b$ be the rank of the sum of their median steps minus the rank of the intersection. Then
$$
                 \delta=1-\cos(\pi b).
$$
Indeed write the scores as projections of a standard isotropic Gaussian in the plane onto two unit directions at angle $\theta$. Their signs differ on two sectors of total angle $2\theta$. This probability is $b$ by the two-flag splitting and their covariance is $\cos\theta$. Thus a search in Gaussianized systems only needs one rank statistic. A single common median does not certify equality for an arbitrary pair law.

The [checked control](lean/TetraStereo/Combinatorics/SevenTransport.lean) verifies the actual rational matrices in the preceding example, including the two independent directions after the last test. It does not prove the Gaussian or independence arguments in this note.
