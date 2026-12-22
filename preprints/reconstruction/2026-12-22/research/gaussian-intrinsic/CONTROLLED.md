# Total-map approximation by an optimization over two old state subspaces

**Graviterra · Gaussian flags and quantitative reconstruction · Written theorem**

Use the [one-graph occurrence budget](DEGREE.md). Write $t$ for the hidden scalar $U$ and $V$ for the unary space. All old labels and maps are free. Write $r$ for rank with unary mass one and $r_x$ for its local profile. The following variational formula applies to **every rectangular rational matrix**, without assumptions on the positions or directions of its poles. It uses just old subspaces of one fixed state space. Neither the dimension of that space nor its matrices depend on the budget.

Let $F$ have $m$ inputs and $n$ outputs. Change the rational parameter if needed so $F$ is regular at infinity. This costs nothing in the budget comparison. For example, with the new variable $s=(t-a)^{-1}$ at a regular value $a$, the old test $g=tv$ is precisely $v=s(g-av)$ and conversely. The generic parameter arguments work in either coordinate by [scalar transfer](VARIABLE.md). Use $t$ henceforth for the chosen parameter. Fix a realization
$$
         F(t)=D+C(tI-A)^{-1}B,\qquad
         B:V^m\longrightarrow W,\quad A:W\longrightarrow W,\quad
         C:W\longrightarrow V^n.                                  \tag{1}
$$
Here $W=V^d$ and these matrices have entries in the old coefficient field. The letter $B$ in this note denotes the input matrix. Minimality is not needed. A realization is obtained by summing the scalar companion constructions of [the two-block theorem](FEEDBACK.md#3-matching-the-bounds-with-old-linear-feedback) over the entries. In fact the formula below works unchanged for arbitrary **old distinguished matrices** in (1).

For old $L\subseteq Y\subseteq W$ put
$$
   P_L(Y)=\text{largest old }P\subseteq Y
                       \text{ with } AP\subseteq P+L,\qquad
   b_L(Y)=r(P_L(Y)\cap L).                                         \tag{2}
$$
Compute $P_L(Y)$ by starting at $P_0=Y$ and iterating
$P_{i+1}=Y\cap A^{-1}(P_i+L)$ to the decreasing rank limit. The same definition applies when $L$ is not contained in the argument of $P_L$.

**Theorem.** The supremum of agreement ranks with $F(t)$ over all total maps of cost at most $h$ is
$$
 \boxed{\quad
   K_h(F)=\sup_{Y,L}
      \big[\, r(B^{-1}Y)-b_L(Y)+b_L(Y\cap\ker C)\,\big] ,
       \quad}                                                       \tag{3}
$$
where the constraints are
$$
       AY\subseteq Y+\operatorname{im}B,\qquad
       L\subseteq Y,\qquad r_x(Y)-r_x(L)\le h\ \text{a.e.}           \tag{4}
$$
Both $Y,L$ are old. The minimum-error problem has infimum $m-K_h(F)$. More precisely **each** competing total map supplies a pair with at least its agreement rank, and **each** admissible pair supplies a total map with at least the displayed rank. Both comparisons hold on all central restrictions simultaneously. Thus attainment on one side is equivalent to attainment on the other. This is an exact reduction to an old-subspace optimization. No compactness or computable finite search for that optimization is asserted.

At zero cost (3) simplifies to
$$
       K_0(F)=\sup_{AY\subseteq Y+\operatorname{im}B}
           \left[ r(B^{-1}Y)-r\big(C(Y\cap A^{-1}Y)\big)\right].    \tag{5}
$$
At positive cost the improvement has a concrete description. One may transmit at most $h$ local ranks of $Y$ through the new graph, with kernel $L$. The term subtracted from $r(B^{-1}Y)$ is the rank of the remaining output ambiguity after this transmission.

## 1. A pencil identity on old subspaces

Old labels are preserved by $t$ and its inverse. On every old space and for each old square map $D_0$ the operator $tI-D_0$ is bijective. Indeed its kernels at $t+i$ for distinct integers $i$ have equal rank by scalar translation and their finite sums are direct by the elementary distinct-eigenvalue argument. Their common rank is therefore zero. Use strictness and rank-nullity. This applies also on an old summand by extending by zero on an old complement.

Existence of the decreasing limit in (2) follows by completeness since the distances telescope. Continuity of the finite operations makes the limit a fixed point, and induction shows it contains every eligible subspace. We claim
$$
    H_L(Y):=\{z\in Y:(A-tI)z\in L\},\qquad
                          r(H_L(Y))=b_L(Y).                         \tag{6}
$$
Every such $z$ belongs to every $P_i$ since $Az\in tP_i+L=P_i+L$ whenever $z\in P_i$. The inclusion in the limit follows also by rank continuity. On $P=P_L(Y)$ choose an old $D_0:P\to P$ with $(A-D_0)P\subseteq L$, possible by an old linear splitting of $P+L$ over $L$. Then $H_L(Y)$ is the inverse image of $L\cap P$ by the bijection $D_0-tI$ of $P$. This proves (6) and gives
$$
           b_L(Y)-b_L(Y\cap\ker C)=r\big(C H_L(Y)\big).             \tag{7}
$$
For $L=Y$, $H_Y(Y)=Y\cap A^{-1}Y$ is already old. This proves the simplification in (5) once (3) is proved.

All old splittings use [old complements and comparison](COMPLEMENTS.md). We shall also use an [old complement to an enlarged subspace](NONAMBIENT.md#3-exact-transversality-by-old-maps) inside an old ambient summand. For the latter, add an old complement of the ambient summand to the subspace to be complemented, take an old complement in the whole space, and project that complement back to the summand.

## 2. The upper bound from an arbitrary presentation

Write $E=V^h$. An arbitrary total graph of cost at most $h$ has an old presentation
$$
          (u,y)\in\Gamma_T
            \iff\exists v\in E\quad (u,y,v,tv)\in\mathcal R          \tag{8}
$$
by [the occurrence convention](DEGREE.md#1-converting-a-finite-construction-to-a-single-old-relation). Treat $z\in W$ and $v\in E$ as a pair of states. An old transition from $(z,v)$ with input $u$ to $(Az+Bu,g)$ is allowed when
$$
                           (u,Du+Cz,v,g)\in\mathcal R .              \tag{9}
$$
Take the largest old $X\subseteq W\oplus E$ such that each state in $X$ has at least one allowed transition to $X$. It exists by starting with the whole space and iterating the operation of taking the states with a transition into the preceding space. These are old linear subspaces. The operation is rank continuous by its finite relation presentation, so the decreasing limit is a fixed point. Every transition whose next state is $t$ times its current state has its current state in $X$ by the induction used in (6).

Let $M$ consist of the tuples $(z,v,u,g)$ describing transitions in $X$, with both states in $X$. The map
$$
                  M\longrightarrow X,\qquad
                    (z,v,u,g)\longmapsto(Az+Bu-tz,g-tv)
$$
is onto. Indeed choose an old linear section of the current state projection $M\to X$. It gives an old next-state map on $X$ and subtraction of $tI$ makes that map bijective. Consequently the kernel has rank $r(M)-r(X)$.

Write $k=r(\Gamma_T\cap\Gamma_F)$ and
$$
              w=r\{v:(0,0,v,tv)\in\mathcal R\}.
$$
The same kernel has rank $k+w$. In fact $(tI-A)z=Bu$ determines $z$ uniquely and the inputs it permits are exactly the agreement inputs, each with the witness freedom in (8). Thus
$$
                          k+w=r(M)-r(X).                           \tag{10}
$$

Let $Y$ be the projection of $X$ to $W$ and $Z=\{v:(0,v)\in X\}$. Choose an old complement to $Z$ in $E$. There is an old map $\phi:Y\to E$ taking values in that complement such that
$$
                      X=\{(z,\phi z+v_0):z\in Y,\ v_0\in Z\}.
$$
Put $L=\ker\phi$. The transition property gives $AY\subseteq Y+\operatorname{im}B$ and the local rank of $Y/L$ is at most $h$. Thus (4) holds.

Set $Y_0=Y\cap A^{-1}Y$ and $U_Y=B^{-1}Y$. The possible inputs of $M$ lie in $D_Y=B^{-1}(Y+AY)$, with
$$
                r(D_Y)=r(U_Y)+r(Y)-r(Y_0).                         \tag{11}
$$
Indeed the induced map $u\mapsto Bu\bmod Y$ from $D_Y$ is onto $(Y+AY)/Y$ by controlled invariance, and its kernel is $U_Y$.

On the subspace $J$ of $M$ with $u=0$, consider
$$
                              \psi(z,v,0,g)=g-tv .
$$
Here $z\in Y_0$, $v\in\phi z+Z$ and $g\in\phi Az+Z$. Hence, with $H=H_L(Y)$,
$$
             r(\psi J)
                \le r(Z)+r\big(\phi(A-tI)Y_0\big)
                 =r(Z)+r(Y_0)-r(H).                                \tag{12}
$$
In fact $H\subseteq Y_0$ since $L\subseteq Y$, and it is the kernel of this last map on $Y_0$. For a tuple in $\ker(\psi|_J)$ we have $g=tv$, so $z\in H$. The zero input in (8) forces $Cz=0$ by single-valuedness. Projecting this kernel onto $z$ therefore shows
$$
            r\ker(\psi|_J)\le r(H\cap\ker C)+w .                    \tag{13}
$$
For the kernel of the projection one only needs that the surviving $v$ is a zero-input, zero-output witness.

Use $r(M)\le r(D_Y)+r(J)$, (11)–(13) and $r(X)=r(Y)+r(Z)$ in (10). The result is
$$
                             k\le r(U_Y)-r(CH).                     \tag{14}
$$
In particular all auxiliary vertical directions $Z$ have canceled from the bound. By (7) this is the desired upper bound for the old pair just constructed.

## 3. Construction from an arbitrary pair

Conversely take $Y,L$ as in (4). Use old comparison to choose an old $\phi:Y\to E$ with kernel $L$, and retain $H,Y_0,U_Y,D_Y$ as above. We first find an old $J\subseteq Y_0$ satisfying
$$
           r(J)=r(Y_0)-r(CH),\qquad J\cap H\subseteq\ker C .         \tag{15}
$$
Put $J_0=Y_0\cap\ker C$. Take an **old** complement $J_1$ of $J_0+H$ inside $Y_0$ by old transversality. Then $J=J_0+J_1$ has the stated properties, since $J\cap H=J_0\cap H$ and the removed rank is $r(H)-r(H\cap J_0)$.

The old space
$$
        \{(z,u): z\in Y,\ Az+Bu\in Y\}
$$
projects onto $D_Y$. Take an old linear section $u\mapsto(z_*(u),u)$. Restrict the space to the old subspace
$$
      M_*=\{(z_*(u)+j,u):u\in D_Y,\ j\in J\}.
$$
Use as the old relation $\mathcal R$ in (8) the following image of $M_*$,
$$
                      (u,Du+Cz,\phi z,\phi(Az+Bu)).                \tag{16}
$$
The resulting graph, initially on a possibly partial domain, uses just $h$ occurrences. It is single-valued. Indeed an output over input zero is $Cz$ for some $z\in J$ with $\phi(A-tI)z=0$, so $z\in J\cap H$ and (15) makes this output zero.

Every $(z,u)\in M_*$ with $Az+Bu=tz$ gives agreement. The equation loses at most $r(Y)$ rank, and $u$ uniquely determines $z$ there. Hence the agreement rank is at least
$$
                r(D_Y)+r(J)-r(Y)=r(U_Y)-r(CH)
$$
by (11) and (15). Finally take an old complement to the partial domain in $V^m$ by old transversality and add the zero map on that complement. This gives a total graph without spending another occurrence or losing any agreement. All arguments commute with restriction by the old central projections, including the local packing for $\phi$. This proves (3). $\square$

## 4. Evaluation of the old tests

There is also a maximization formula for (2) using just a single old subspace at a time,
$$
                    b_L(Y)=
            \max_{P\subseteq Y}
                \left[r(P)-r\big((AP+P+L)/L\big)\right].            \tag{17}
$$
Indeed the image of $A-tI$ on $P$ modulo $L$ is contained in $(AP+P+L)/L$ by old scalar stability. Its kernel has rank at most $b_L(Y)$ by (6). The choice $P=P_L(Y)$ gives equality by (2). Quotient ranks in this expression are differences of ranks of old subspaces.

One may instead compute (7) by taking the ordinary old map $A-aI$ at distinct constants $a$ in the coefficient field. The image ranks of $A-aI$ into the quotient by $L$ on $Y$ and on $Y\cap\ker C$ converge to their generic ranks by [pencil interpolation](SPECIALIZATION.md#2-the-interpolation-bound). Taking the difference of the kernel ranks gives (7) in the limit. Thus the objective in (3) can be evaluated entirely in the old geometry. The remaining issue for a finite formula is optimizing over the two old subspaces themselves.

## 5. Optimizing the transmitted subspace for fixed $Y$

Fix a controlled $Y$, with $Y_0=Y\cap A^{-1}Y$. For $Z\subseteq Y_0\cap\ker C$ old put $T_Z=Z+AZ\subseteq Y$. Use superscript $x$ on $b$ for the local profile in (2). The infimum of the output penalty (7) over the allowed $L$ equals
$$
       \inf_{Z\subseteq Y_0\cap\ker C}
       \int\left(
          \max\{ b^x_{T_Z}(Y),\,r_x(Y_0)-h\}-r_x(Z)
       \right)\,d\mu(x).                                           \tag{18}
$$
This second optimization uses subspaces of the **old invisible part** $Y_0\cap\ker C$ independent of the budget.

For the lower bound take any $L$ and let $Z=P_L(Y\cap\ker C)$. Then $T_Z\subseteq Z+L$. Work in local ranks. We have
$$
   b_{T_Z}(Y)\le b_{Z+L}(Y)
       \le b_L(Y)+r(Z)-r(Z\cap L).
$$
Indeed enlarging the target $L$ of $A-tI$ increases the inverse-image rank by at most the enlargement rank. Also $b_L(Y)\ge r(Y_0)-h$, since testing $(A-tI)z\in L$ on $Y_0$ costs at most $h$. Subtract $b_L(Y\cap\ker C)=r(Z\cap L)$ to obtain the lower bound.

Conversely fix $Z$ and take $L\supseteq T_Z$ of local rank $\max(r(T_Z),r(Y)-h)$ such that
$$
                      b_L(Y)=\max\{b_{T_Z}(Y),r(Y_0)-h\}.
$$
Such an old enlargement exists by [old transversality](NONAMBIENT.md#3-exact-transversality-by-old-maps). Indeed in $Y/T_Z$ the subspace $((A-tI)Y_0+T_Z)/T_Z$ has rank $r(Y_0)-b_{T_Z}(Y)$. Take an old subspace of the prescribed extra dimension meeting it in the least possible profile by first using an old complement and then enlarging if needed. Its preimage is $L$. The stated formula follows by rank-nullity. Since $(A-tI)Z\subseteq L$, the subtracted kernel term $b_L(Y\cap\ker C)$ is at least $r(Z)$. This proves (18).

In particular if $C$ is injective, for each controlled $Y$ the **exact** best displayed value in (3) is the integral of
$$
                r_x(B^{-1}Y)-\max\{0,r_x(Y\cap A^{-1}Y)-h\}.         \tag{19}
$$
The best $L$ for this $Y$ exists, since $Z=0$ is forced in (18).

## 6. Closed formula for every matrix resolvent

Suppose $A$ is any $d$ by $d$ matrix over the old coefficient field $k$, $B$ is surjective, and $C$ is injective. Let
$$
                g=\max_{a\in k}\dim_k\ker(A-aI)
$$
using ordinary finite-dimensional kernels in this display only. Then the infimum operator error is attained by a total map and equals
$$
 \boxed{\qquad
        m-K_h(F)=\max\left(0,\frac{d-h}{2},g-h\right).
       \qquad}                                                     \tag{20}
$$
This includes arbitrary Jordan blocks, nonsplit characteristic polynomials and any number of distinct poles of the full matrix resolvent $F=(tI-A)^{-1}$. For example a single nilpotent Jordan block of size $d\ge2$ has agreement $d/2$ already at zero budget and error $(d-h)_+/2$ thereafter. Its single nonzero Smith pole order is $d$, so the simultaneous pole bound alone would permit error one at zero budget regardless of the size.

All $Y$ satisfy the control constraint. Let $y=r_x(Y)$ and $s=r_x(Y+AY)-y$. Then $r_x(Y_0)=y-s$ and $r_x(B^{-1}Y)=m-d+y$. Formula (19) therefore gives the local error
$$
                           \max\{d-y,d-s-h\}.
$$
Since $s\le d-y$ and $s\le d-g$ by replacing $A$ with $A-aI$, this is at least the right side of (20).

Here is the construction attaining the bound. For $h\ge d$ use $Y=W$ in (19). Otherwise set $s_*=\min((d-h)/2,d-g)$. We need $Y$ of rank $d-s_*$ with $Y+AY=W$. For the possibly half-integral dimensions use two copies of the ordinary $k^d$ and $A\oplus A$. We show that the transpose operator $J=A^{\mathsf T}\oplus A^{\mathsf T}$ on $k^{2d}$ admits a subspace $S$ of dimension $2s_*$ with
$$
                         S\cap J^{-1}S=0 .                         \tag{21}
$$
Taking its ordinary annihilator gives a space of dimension $2d-2s_*$ whose sum with its image under $A\oplus A$ is the whole space. Realize this model on $2d$ copies of an old summand of profile $1/2$ by splitting each of the $d$ coordinates into two isomorphic halves. Use the same identifications on all coordinates, so the coefficient matrices act unchanged on both halves. The resulting $Y$ has the required profile and sum. In (19) its error is $\max(s_*,d-s_*-h)$, precisely (20).

For completeness, on a space of dimension $N$ over an infinite field of characteristic zero, a matrix $J$ admits (21) in dimension $s$ whenever $2s\le N$ and every eigenspace over the algebraic closure has dimension at most $N-s$. Take a generic $(N-s)$ by $N$ matrix $R$ of algebraically independent entries over that closure and put $S=\ker R$. A nonzero $v$ with $Rv=RJv=0$ may be normalized to have one coordinate one. If $v,Jv$ are independent, the entries of $v$ have transcendence degree at most $N-1$. Over the field generated by them the rows of $R$ each lose two free entries. This contradicts algebraic independence since $2(N-s)>N-1$. If $v$ is an eigenvector its normalized coordinates have transcendence degree at most $N-s-1$ and each row loses one free entry, again impossible. Thus the stack of $R,RJ$ has a nonzero maximal minor as a polynomial, and one may specialize to the original infinite field keeping it nonzero and $R$ of full row rank.

For $J=A^{\mathsf T}\oplus A^{\mathsf T}$ the eigenspaces at coefficients in $k$ have dimension at most $2g$. Any eigenvalue outside $k$ has at least one distinct conjugate with the same eigenspace dimension, so each such dimension is at most $d$. Both bounds are at most $2d-2s_*$, proving (21) and completing the argument.

## 7. Countably many simple poles on old summands

There is an extension of (20) to the [countable block setting](BLOCK-SPECTRA.md) when every scalar block has degree at most one. The old summands may be noncentral and have varying local profiles. Work on $V^m$ with a countable old direct-sum decomposition in rank. Let $w_a(x)$ denote the sum of local ranks of the degree-one blocks with pole $a$ on the projective line over $k$. Constants are omitted. Set
$$
                w(x)=\sum_a w_a(x),\qquad g(x)=\sup_a w_a(x).
$$
Then the least image-rank error for total maps of budget $h$ is attained and equals
$$
                    \int \max\{0,(w(x)-h)/2,g(x)-h\}\,d\mu(x).     \tag{22}
$$
This does not require a common regular value outside the countable pole set.

For the lower bound, at two independent parameter values the difference of targets has local rank $w$. The difference of competitors has rank at most $h$ by the one-sender, one-receiver comparison of [the occurrence theorem](OCCURRENCE-FLAGS.md#2-a-comparison-at-several-parameters). This gives $2e+h\ge w$ locally, where $e$ is the local error. Substitutions on the target series are valid by continuity and old splitting. For a fixed pole $a$, restrict the input and project the output to its combined block. Subtract old constants and rescale the component outputs by old nonzero constants, separately on each summand. This makes the target a single degree-one scalar on that combined block. The chosen rescaling and inverse are old by summable ranks of the tails. The scalar bound gives $e+h\ge w_a$. Explicitly at an independent parameter value the competitor's difference from the first target scalar is bijective on this block by the independent-eigenvalue argument. Changing the competitor back to its first value costs at most $h$. These inequalities give the lower bound simultaneously at all poles.

For attainment work in local profiles. Match all constants freely and spend $\min(h,w)$ on direct matches of degree-one blocks. Packing uses [old comparison](OCCURRENCE-FLAGS.md#4-packing-a-mixture), with one occurrence for each unit of matched rank. Infinitely many summands cause no issue. Put the local input and output identifications and old equations for the occurrence into a single old relation by taking the rank sum on disjoint summands, just as for the chain construction in [the section theorem](POLYNOMIAL-SECTIONS.md#4-a-single-finite-construction-for-countably-many-chains).

On the event $w>h$ put $r=w-h$ and $b=\max(r/2,g-h)$. The direct matches can be chosen so all remaining pole groups have mass at most $b$. Indeed one must first remove $(w_a-b)_+$ from each group. If there is only one positive request it is at most $h$ by the definition of $b$. If there are two or more, their sum is at most $w-2b\le h$. Spend the remaining amount in enumeration order. All operations are measurable.

Arrange the residual groups consecutively on $[0,r)$ and pair opposite points $s,s+r/2$ for $0\le s<r/2$. At most $\max(0,b-r/2)$ of these pairs have the same pole, since only one group can have mass exceeding $r/2$. On a pair with different poles, identify the summands by an old isomorphism. The two scalar functions $f,g_1$ satisfy
$$
                       g_1=\alpha+\beta/(f-\gamma),
                    \qquad \alpha,\beta,\gamma\in k,\quad\beta\ne0 ,
$$
because the change between them is fractional linear and they have different poles. The old map $(u,v)\mapsto(\gamma u+v,\beta u+\alpha v)$ agrees on one full copy, given by $u=(f-\gamma)^{-1}v$. On same-pole pairs use zero. Thus the error is at most $r/2+\max(0,b-r/2)=b$. Splitting groups into the indicated pieces is realized by old profile selection, refining further by the countable original blocks. All maps on the residual pairs are old, with the countable sum justified by the rank of omitted summands. This proves (22).

## 8. A maximal independent pair of subspaces for any old operator

The resolvent formula in Section 6 extends to **every old distinguished operator $A$**, even when it is not a matrix of coefficient scalars. We prove the underlying geometric statement in more general form. It also gives an attained maximum for commutator rank when the test element belongs to the algebra in which the commutator is taken.

Let $W=V^d$. Use either the old completed labels and their maps, or the completion after adjoining a commutative scalar field as in [the enlarged-center theorem](ENLARGED-CENTER.md). Write $k$ for the corresponding constant field. In either case assume the local comparison, complements and splitting of [the old](COMPLEMENTS.md) or [the enlarged](NONAMBIENT.md#3-exact-transversality-by-old-maps) algebra, and that the center consists of countable measurable pastes of $k$-scalars. For any distinguished endomorphism $A$ of $W$ put
$$
        b(x)=\min\left(\frac d2,\ 
                    \operatorname*{ess\,inf}_{a\in k} r_x((A-aI)W)\right).
$$
There exists a distinguished subspace $X\subseteq W$ of profile $b$ on which $A$ is injective and with $X\cap AX=0$.

The upper bound is immediate, since $X+(A-aI)X=X+AX$ and the sum has twice the rank of $X$. We prove attainment in two steps.

**First take a maximal subspace by inclusion.** Call $X$ independent if the addition map $X^2\to W$, $(v,w)\mapsto v+Aw$, is injective. An increasing chain has an independent upper bound. Indeed choose an increasing sequence from the chain approaching the supremum rank. Its rank limit contains every member by the total order, rank continuity and strictness, and the identity $r(X+AX)=2r(X)$ is preserved. Thus an inclusion-maximal independent $X$ exists. Put $Y=X+AX$ and choose a complement $Z$. Write $\pi:W\to Z$ for the projection along $Y$.

We claim $AY\subseteq Y$. Otherwise choose a subspace $P\subseteq Y$ on which $\pi A$ is injective with image $Z_1$ of positive rank and profile at most half that of $Z$. This uses a complement to the kernel followed by splitting. Choose $Z_2\subseteq Z$ disjoint from $Z_1$ with the same profile and an isomorphism $w:P\to Z_2$. For one of $c=0,1$, the map
$$
                     P\to Z/Z_2,\qquad v\mapsto\pi A(cv+wv)\bmod Z_2
$$
has positive rank since their difference is injective. Restrict to a positive subspace where it is injective. The vectors $cv+wv$ on that subspace and their images under $A$ are independent modulo $Y$, contradicting maximality.

The induced map $S=\pi A|_Z$ preserves every distinguished subspace of $Z$. Indeed if $S L$ is not contained in $L$ some positive part of $L$ maps injectively modulo $L$ and would enlarge $X$. Thus on the support of $Z$ the map $S$ is multiplication by a central measurable scalar $\lambda$. Here are details of this last inference. Split $Z$ into two isomorphic halves. The two restrictions of $S$ are identified by the isomorphism since its graph is invariant. Every distinguished endomorphism of the first half also commutes with its restriction, by taking the graph into the other half. This corner-central map is a restriction of a central map on the support. To see this, partition the support into events on which the rank of the half is bounded below by a positive constant. On each event complete the half to a decomposition of $W$ into finitely many summands isomorphic to subspaces of the half. Transport the map to each summand. It commutes with every map between summands since such maps can be extended by zero to endomorphisms of the half, and the half-map commutes with all its projections. The resulting operator on $W$ is central. The center description on $W$ follows from that on $V$ by matrix units. Countable pasting gives $\lambda$.

**Now exchange a part of $X$.** Off the support of $Z$ the desired rank already holds, so restrict to its support. Put $D_0=A-\lambda I$. Then
$$
               D_0 W\subseteq Y=X\oplus D_0X .
$$
Let $u=r_x(X)$ and $\delta=b-u\ge0$. Since $\lambda$ is a countable central paste, $r_x(D_0W)\ge b$. As $D_0 X$ has profile $u$, the space $X\cap D_0W$ has profile at least $\delta$. Split off a subspace $X_0$ of that profile from $X\cap D_0W$, and write $X=X_0\oplus X_1$. Set $Y_1=X_1+D_0 X_1$. The two maps
$$
                         W\to W/Y,\qquad W\xrightarrow{D_0} W/Y_1
$$
both have local rank at least $2\delta$. For the first, use $d-2u\ge2\delta$. For the second, $D_0 W$ contains both $X_0$ and $D_0 X_0$, independent modulo $Y_1$.

Choose a common subspace $P$ of profile $2\delta$ on which both maps are injective. For detail, enlarge both kernels to subspaces of profile $d-2\delta$. Two such subspaces admit a common complement. Split off their intersection, pair the two disjoint residual summands by an isomorphism, and use its diagonal together with a complement of their sum and the intersection. This gives $P$.

Now $P$ is disjoint from $Y$, and $D_0P\subseteq Y$ has profile $2\delta$ and is disjoint from $Y_1$. Therefore $X_1+P$ and its $D_0$-image form an independent pair. The same holds with $A$ since $\lambda$ preserves every label. The new subspace has profile $u-\delta+2\delta=b$, proving the assertion.

**First consequence.** In Section 6 allow any old $A$ and let $B,C$ be any old surjection and injection as there. Put $g(x)=\operatorname*{ess\,sup}_{a\in k}r_x\ker(A-aI)$. The optimal total error is attained and equals
$$
                \int\max\left(0,\frac{d-h}{2},g(x)-h\right)d\mu(x).
                                                                    \tag{23}
$$
The upper bound on $s$ in Section 6 applies separately to all constants $a$, hence to the essential extremum. For $h<d$ take a subspace $X'$ of the independent $X$ just constructed with profile $s_*=\min((d-h)/2,d-g(x))$. Let $Y=X'+Z'$ where $Z'$ complements $X'+AX'$. Then $r_x Y=d-s_*$ and $Y+AY=W$. Use (19), proving (23).

**Second consequence.** In either of the two stated algebras the maximum local commutator profile against distinguished endomorphisms of $W$ is $2b(x)$, simultaneously attained by one square-zero map. Indeed define $J:W\to X$ by $J(Av)=v$ on $AX$, zero on $X$ and on a complementary summand. Then $[A,J]$ maps $X$ onto $X$ and maps $AX$ onto $AX$ modulo $X$. Its rank is at least $2b(x)$, and the matching upper bound uses $[A,J]=[A-aI,J]$ for each constant scalar. This gives attainment in the algebra itself. The [relative attainment proof](ATTAINMENT.md) strengthens this to old test maps against arbitrary enlarged operators under the scalar-extension assumptions of [the relative commutator theorem](COMMUTATOR.md).
