# An exact algebraic test for the shear and a counterexample with all its finite ranks

**Graviterra · Gaussian flags and reconstruction · Written proofs**

Use the original old model $W$, the old algebra $A$, constant coefficient field $B$, and original shear $U$ as in CONJUGACY.md. Put
$$
                     R=A[t],\quad t\text{ central},\qquad
                     \mathfrak c=2^{\aleph_0}.
$$
Every old-label endomorphism $T$ commutes with $A$, giving a left $R$-module $W_T$ with $t$ acting by $T$. Conversely an isomorphism of such modules is precisely a conjugacy by a member of $G_D$.

**Theorem.** The shear module $W_U$ is an injective envelope of $R^{(\mathfrak c)}$. For an arbitrary old-label endomorphism $T$ we have the following criterion without assuming a ranked extension.
$$
 \boxed{\quad T\sim_{G_D}U
     \quad\Longleftrightarrow\quad
 \begin{array}{l}
    W_T\text{ is injective over }A[t],\\
    \displaystyle\lim_{n\to\infty}\frac{r(\sigma_D(x,Tx,\ldots,T^{n-1}x))}{n}>0
                                            \quad(0\ne x\in W),\\
    R^{(\mathfrak c)}\hookrightarrow W_T\text{ over }R .
 \end{array}\quad}                                                 \tag{1}
$$
An injective module means one in which every homomorphism from a submodule of an arbitrary module extends to the entire module. Section 1 gives a concrete countable system test for injectivity. The third line means continuum many vectors such that **all** their forward iterates are jointly free over $A$ on each finite list of distinct vector and exponent pairs. Equivalently, each such finite list has full product old support. This includes the degree-zero terms.

The third condition is essential. On the original old space there is a $T$ satisfying both preceding conditions and realizing **every finite construction with old parameters and the new graph with exactly the shear ranks and operations**. Its finite-construction predicates have literal intersections whenever their infimum is again a finite construction, and all consistent families of their cosets have a common point. In particular $T^{(n)}-a$ is bijective for every $n\ge1$ and $a\in M_n(A)$. Yet $W_T$ does not even contain $R^2$, so $T$ is not conjugate to $U$. By NONAMBIENT.md there is no extension by **complete label sorts** on this space containing this very graph with the old predicates. Thus the distinction between all finite ranks and ranked extendibility is genuine, even with actual vector bijectivity of every matrix resolvent.

We write $\sigma_D$ for the least old support and $\ell$ for old operator rank. All polynomial rows and matrices have coefficients in $A$ unless otherwise specified. Matrix products use the usual order, with columns of vectors on the left module.

## 1. Polynomial equations detect the exact image

Let $M(t)$ be a polynomial matrix with $b$ outputs. In the original enlarged model one has
$$
       \operatorname{im}M(U)=
          \bigcap_{\substack{a\in R^{1\times b}\\ aM=0}}\ker a(U).   \tag{2}
$$
In particular these are formal row relations over $R$.

To prove this, let $Y$ be the label on the right. The meet is literal by the original arithmetic model, and it contains the left side. For degree bound $d$ on $M$ take the two $B$-spaces of powers of $U$ of lengths $n$ and $n+d$, starting at $1$. Form the old coefficient-transfer matrix $\widehat M$ with $bn$ outputs as in NONAMBIENT.md §1 or VARIABLE.md §2. Its row $(i,j)$ is the coefficient row of $t^j M_{i,\bullet}$, $0\le j<n$. Its rank satisfies
$$
                       r(\widehat M)\le(n+d)r(M(U)).
$$
If an old row $c$ annihilates $\widehat M$, then $a_i(t)=\sum_{j<n} c_{ij}t^j$ satisfies $aM=0$. Thus $c$ kills the list of iterates of every vector of $Y$ up to exponent $n-1$. The common kernel of old rows annihilating an old image equals the image, by projection off that image. Hence the list of iterates on $Y$ lies in $\operatorname{im}\widehat M$. The independent-list inequality of VARIABLE.md §1 yields
$$
                n\,r(Y)\le r(\widehat M)\le(n+d)r(M(U)).
$$
Let $n$ increase and use strict rank. This proves (2).

Now $W_U$ is injective over $R$. Indeed for a left ideal $I$ and an $R$-linear $f:I\to W_U$ ask for $v$ with $p(U)v=f(p)$ for all $p\in I$. Every finite list is solvable by (2) with $M$ the column of the listed polynomials, since any formal row relation holds on their $f$-values. These solution sets are cosets of enlarged labels. The original coset intersection theorem CONJUGACY.md §1 applies to the entire list. The resulting $v$ extends $f$ by $p\mapsto p(U)v$. This ideal property proves injectivity directly. Take a maximal partial extension to a submodule $H$ of a module $M$ and a new $x\in M\setminus H$. Extend the map $p\mapsto f(px)$ from the ideal $\{p:px\in H\}$ to $R$. Its value at $1$ gives an image of $x$ extending the map consistently on $H+Rx$, a contradiction.

For any $T$ the injectivity condition in (1) can equivalently be tested by countable lists. For every countable sequence $p_i\in R,b_i\in W$ such that every finite left row relation on the $p_i$ holds on the $b_i$, require a $v$ with $p_i(T)v=b_i$ for all $i$. This is exactly the ideal property on countably generated ideals. To see it suffices, on each bounded degree the coefficient metric is separable by separability of $A$. In any left ideal choose a countable dense subset at each degree bound. A module homomorphism $f$ on the ideal satisfies
$$
                       |f(p)|_D\le\sum_j\ell(p_j)
                  \qquad\big(p=\sum_j p_jt^j\big),
$$
since a projection onto the join of the coefficient images fixes $p$ by left multiplication and thus fixes $f(p)$. The same estimate holds for evaluation on a fixed $v$. The equations on the chosen countable subset therefore imply all of them.

## 2. Growth of old supports and essential submodules

For $x\in W_T$, write $H_n=\sum_{i<n} AT^i x$. Its finite projective dimension in the normalization of FINITE-ORBITS.md §2 is the rank of the old support of this list, by the row module argument there. The increment $H_{n+1}/H_n$ is the image of the generator $T^n x$, with annihilating left ideal
$$
                I_n=\{a\in A:aT^n x\in H_n\}.
$$
These ideals are closed, since finite sums of cyclic modules are closed and coefficient evaluation is continuous. They increase with $n$, by commutation with $T$. Write $I_n=Aq_n$ by MODULES.md §1. The increments have dimensions $1-\ell(q_n)$, by splitting the finite module map from $A$ and using additivity. Thus the limit in (1) exists for every $T$. If the closure of the union of the ideals is $Aq$, the limit equals $1-\ell(q)$. Indeed $q$ is approximated in rank by elements in the union and every element of $Aq_n$ has rank at most $\ell(q_n)$, while $q_n\in Aq$.

For $T=U$ this limit is positive whenever $x\ne0$. For the old support $P_n$ of its first $n$ iterates let $Y_n$ be the enlarged label of all vectors whose list of iterates lies in $P_n$. The independent-list inequality gives
$$
                r(P_n)\ge n\,r(Y_n)\ge n\,r(\sigma_{\rm enlarged}(x)).
$$
The last rank is strictly positive by literal enlarged meets.

Conversely, for any module in (1) with positive growth, take $p=1-q$ for the ideal just computed. Then $p\ne0$, and
$$
                    Rp\ \longrightarrow\ Rx,\qquad b\mapsto bx
                                                                    \tag{3}
$$
is injective. In fact the leading coefficient of a nonzero relation belongs to the union of the $I_n$, whereas that of a polynomial in $Rp$ belongs to $Ap$, disjoint from $Aq$. In particular no nonzero vector has **essential** annihilator, where a submodule is essential if it intersects every nonzero submodule nontrivially. Indeed $Rp$ misses its annihilator. Also every nonzero submodule contains one of the projectives in (3).

## 3. The envelope and its uniqueness

There are $\mathfrak c$ independent copies of $R$ in $W_U$. Use the coordinate readouts of CONJUGACY.md §1 with full product support for every finite list. A polynomial row killing such a list has zero operator row by the support test for its kernel. No nonzero polynomial over $A$ acts as the zero operator. Indeed the old coefficient row would annihilate the whole list of the first $n$ iterates on all of $W$, and the independent-list bound forces its kernel to have full rank $n$.

Consider any $W_T$ satisfying (1). Starting with these prescribed $\mathfrak c$ free copies, take a maximal independent family of submodules isomorphic to $Rp$ for nonzero old idempotents $p$. By (3) the algebraic direct sum of the family is essential in $W_T$. Its size bound gives at most $\mathfrak c$ summands. It is isomorphic to $R^{(\mathfrak c)}$. Indeed $R=Rp\oplus R(1-p)$ and a countable sum of free modules absorbs one extra $Rp$ by shifting the $Rp$ coordinates. Allocate disjoint countable subfamilies to all extra summands.

An essential extension which is injective is an injective envelope. For clarity the identification of the two essential free sums extends to an isomorphism of the full modules. Extend by injectivity of the target. The kernel is zero by essentiality in the source. The image splits by injectivity of the source, and the complementary summand must vanish by essentiality in the target. The resulting $R$-isomorphism is an old label automorphism by MODULES.md, and it conjugates $T$ with $U$. This proves (1), including necessity by transport.


## 4. A summand having every finite rank and the wrong conjugacy class

Inside $W_U$ keep only one free cyclic $F\simeq R$ from Section 3. There exists a direct $R$-summand $H$ of $W_U$ containing $F$ essentially. Here is a construction without any envelope existence theorem. Take a maximal submodule $Y$ disjoint from $F$. Then $F\oplus Y$ is essential. Extend its projection onto $F$ to an endomorphism $e$ of $W_U$ by injectivity. A map vanishing on any essential submodule $J$ vanishes everywhere. Indeed for each $x$ the ideal $\{a\in R:ax\in J\}$ is essential. Given a nonzero left ideal $I$, either $Ix=0$ or $Ix$ meets $J$ nontrivially. This ideal annihilates the value of the map at $x$, so Section 2 applies. In particular $e^2-e=0$. The summand $H=eW_U$ contains $F$ essentially since $H\cap(F\oplus Y)=F$.

As an old module $H$ is faithful because it contains $R$, and complete because $e$ is $A$-linear and hence old-continuous. It is injective over $R$ as a direct summand of an injective module. Its old growth numbers are unchanged by restriction. Both $e$ and $1-e$ preserve every old predicate and commute with $U$, hence split every finite construction $P\in D_0$ on old labels and $U$. In particular finite operations, including projection and existential witnesses, on $H$ are exactly the restrictions of those on $W_U$.

These restrictions reflect every finite inclusion. For a nonzero finite $P$ choose an old complement $O$ by NONAMBIENT.md §3. Projection onto $P$ along $O$ is a finite construction. If $P$ vanished on $H$, then the whole relevant power of $H$ would be contained in $O$, impossible by old faithfulness since $O$ is proper. If $P\not\subseteq Q$, intersect $P$ with an old complement of $P\cap Q$. This gives a nonzero finite label disjoint from $Q$ and detects the failure after restriction. Thus transporting the numerical ranks onto these restrictions gives exactly the same finite ranked diagram, without collapsing any predicates.

Arbitrary consistent families of cosets of finite labels in $H$ have a simultaneous solution. Solve in $W_U$ and apply $e$. An intersection of finite terms whose abstract meet in the completed diagram is a finite term is automatically literal on $H$, by restriction of the equality of sets in $W_U$. The differences $U^{(n)}-a$ commute with the summand projection, so their inverses in the original model restrict to actual inverses on $H^n$. By UNARY.md and MULTIPLICITY.md the old complete model $H$ has density continuum on every positive event and is isomorphic on old labels to the original model. Transport the restricted operator back by that isomorphism.

It remains to show $R^2$ does not embed in $H$. First an essential left ideal $I\subseteq R$ contains a copy of $Rp$ for some old idempotent $p$ of rank greater than $3/4$. The leading coefficients in $I$, together with zero, form a left ideal of $A$ by multiplying by powers of $t$ to align degrees. Its rank closure is $Aq$ for an idempotent $q$. If $q\ne1$, then $R(1-q)$ misses $I$, impossible. Approximate $1$ by a leading coefficient $a$ of some $f\in I$ with $\ell(a)>3/4$. Use a generalized inverse $b$ and $p=ba$. Then $p$ is idempotent of rank $\ell(a)$ and the leading coefficient of $bf$ is $p$. Right multiplication by $bf$ injects $Rp$ into $I$ by the leading term.

If two free cyclic summands of $R^2$ embedded independently in $H$, each would meet $F$ in an essential left ideal of that copy of $R$. Thus $Rp_1\oplus Rp_2$ would embed in $F\simeq R$ with both ranks greater than $3/4$. For any such embedding the degrees of the two generator images are bounded by some $d$. On lists of polynomials of degree below $n$ the embedding restricts to an old $A$-linear injection
$$
                 (Ap_1)^n\oplus(Ap_2)^n \longrightarrow A^{n+d}.
$$
Dimension comparison gives $n(\ell(p_1)+\ell(p_2))\le n+d$, impossible for large $n$. This proves the counterexample.

## 5. How many free copies can be missing?

The construction can start with any nonzero number $\kappa\le\mathfrak c$ of the free copies. Write $H_\kappa$ for the resulting injective summand containing $R^{(\kappa)}$ essentially. All preceding finite tests and old-model conclusions hold unchanged. The largest cardinality of an independent family of free $R$-cyclic modules in $H_\kappa$ is exactly $\kappa$.

For finite $\kappa$, argue as in Section 4 with $\kappa+1$ alleged free copies and constituent ranks chosen greater than $\kappa/(\kappa+1)$. For infinite $\kappa$, each free copy contains, inside the essential sum, a copy of some $Rp$ of rank greater than $3/4$. The image of its generator uses only finitely many coordinates of the essential sum. At most finitely many independent such submodules can use a fixed finite set of coordinates, by the polynomial degree comparison on every finite list. There are only $\kappa$ finite subsets. This proves the cardinal bound. In particular even fixing the finite term diagram, the full polynomial injectivity property, positive growth and every matrix resolvent does not fix the module multiplicity.

The proof also gives a concrete test involving only old supports for the last condition of (1). For any finitely many of the candidate vectors, test every finite initial rectangle of iterates for full old support. A nonzero row annihilating such a rectangle is precisely a polynomial relation, after collecting its coefficients. Conversely if a rectangle has proper support, project off it and take a nonzero row. Nothing in this criterion requires computing the arithmetic value of $B$.


## 6. The simultaneous version for arbitrary amenable scalar actions

There is a useful analogue with no choice of polynomial variable. Fix a right amenable division ring $K$ over central $B$ as in NONAMBIENT.md, and suppose one action on the original old model by distinguished graphs in a ranked extension is given, inducing the old action on $B$ and preserving all old predicates. This includes the case of a commutative field with such an action. Write
$$
                             S=A\otimes_B K.
$$
The given model is an injective envelope of $S^{(\mathfrak c)}$. In particular an arbitrary other action of $K$ commuting with $A$ and agreeing on $B$, with no extension assumed for that other action, is conjugate to the first if and only if the resulting $S$-module satisfies the following three conditions.

1. It is injective.
2. No nonzero vector has an essential annihilator.
3. It contains $S^{(\mathfrak c)}$.

To see this, use NONAMBIENT.md §5. Its formal row-kernel property for every matrix over $S$, together with arbitrary enlarged coset solvability, proves injectivity by the argument of Section 1. The representation of $S$ is faithful. For $v\ne0$ choose an old map $d$ carrying the enlarged support of $v$ bijectively onto a nonzero old summand $pV$, by the old transversality theorem of NONAMBIENT.md §3. We can require $pd=d$. The left ideal $Sd$ misses the annihilator of $v$. Indeed $bdv=0$ implies $bd$ kills the support, hence $bp=0$ and $bd=0$. The free family of size continuum is furnished by Section 6 of that note when $[K:B]=\infty$. In finite degree its Section 7 gives a free family even over the enlarged graph algebra, hence over $S$.

Every nonzero left ideal in $S$ contains a copy of $Sp$ for a nonzero old idempotent $p$. Indeed for $0\ne a$ in the ideal, apply the same construction in the given ranked model to $\operatorname{im}a$ in place of the support. Thus $da$ is onto $pV$, and $b\mapsto bda$ injects $Sp$ into the ideal. Consequently in any module satisfying condition 2 every nonzero cyclic submodule contains such a projective. Use a nonzero ideal disjoint from the annihilator. The maximal independent family and absorption argument of Section 3 now proves the envelope claim and the criterion. In particular, given existence of one reference action, these three conditions characterize exactly which other actions on the same old model admit a ranked extension, by transport.

The kernel of the action of the polynomial ring is therefore not the only issue for an arbitrary externally given field of maps. For example, for the division ring containing the original shear and its cubing operator in NONAMBIENT.md §9, the relevant free module condition uses the **entire** specified algebra of operators.
