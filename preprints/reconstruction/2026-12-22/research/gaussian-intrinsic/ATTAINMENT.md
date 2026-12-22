# The sharp relative commutator bound is attained by one old square-zero map

**Graviterra · Gaussian flags and quantitative reconstruction · Written theorem**

Use the setting of [the enlarged-center theorem](ENLARGED-CENTER.md). An old space $W=V^d$ carries the old graph algebra $\mathcal A=M_d(A)$ and the enlarged graph algebra $\mathcal C=M_d(C)$ obtained after adjoining a right amenable division ring $K$ over the old coefficient field. Scalar entries of $K$ act on every coordinate. No commutation between those entries is assumed. Ranks on $W$ have total mass $d$.

Let $T\in\mathcal C$ be arbitrary and put
$$
            b(x)=\min\left(\frac d2,\
                    \operatorname*{ess\,inf}_{a\in K}
                              r_x((T-aI)W)\right).
$$
There is an **old** subspace $X\subseteq W$ of profile $b$ such that $T$ is injective on $X$ and $X\cap TX=0$. In particular there is a single **old** operator $J$, with $J^2=0$ and $r_x(JW)=b(x)$, attaining the [relative commutator bound](COMMUTATOR.md),
$$
       \boxed{\qquad
       r_x([T,J]W)=2b(x)
                  =\operatorname*{ess\,sup}_{a\in\mathcal A}
                                  r_x([T,a]W).
       \qquad}                                                     \tag{1}
$$
All conclusions are simultaneous almost everywhere. The difficulty is that $TX$ will generally be an enlarged label. We extend the independent-subspace argument of [the state-space calculation](CONTROLLED.md#8-a-maximal-independent-pair-of-subspaces-for-any-old-operator) by an incidence test using old operators only.

## 1. Simultaneous old transversality

If $N_i\subseteq W$ are a finite family of enlarged labels with local codimensions at least $p(x)$, there is one old subspace of profile $p$ disjoint from every $N_i$.

Choose an old space $P\subseteq W$ of profile $p$. Seek an old map $u:P\to W$ whose composites $M_i$ into the quotients $W/N_i$ are injective. Quotient notation here may always be replaced by projection onto a distinguished complement. For a current $u$ let $e_i$ denote the global rank of $\ker M_i$. Choose the largest such rank $e$ at index $i$.

If $e>0$, choose an old space $Q$ of the same profile as $\ker M_i$. Use [old transversality](NONAMBIENT.md#3-exact-transversality-by-old-maps) to find an old map $P\to Q$ taking $\ker M_i$ isomorphically onto $Q$, then an old map $Q\to W$ injecting $Q$ modulo $N_i+uP$. The latter quotient has local ranks at least those of $\ker M_i$ by the hypothesis. Their composite $c$ has rank at most $e$. For the pencil $u+q c$ the [rank-increase inequality](COMPLEMENTS.md#2-a-rank-increase) implies that the $i$th composite has supremal rank $r(P)$. The other composites have supremal ranks at least their old ranks. By [pencil interpolation](SPECIALIZATION.md#2-the-interpolation-bound) a single rational $q$ approaches all these suprema simultaneously. We can therefore decrease $\sum_j e_j$ by at least $e/2$ at cost at most $e$ in operator rank.

Repeat. The total changes are summable and the deficits tend to zero. The complete **old** map algebra supplies a limit with all the required injectivities, so its image proves the assertion.

## 2. Detecting a new independent direction

Suppose $Y\subseteq W$ is an enlarged label and $\pi:W\to W/Y$ the quotient. On a positive central event of normalized mass one suppose for some $\gamma>0$,
$$
    r_x(W/Y)\ge\gamma,\qquad
    \operatorname*{ess\,inf}_{a\in K}r_x\big(\pi(T-aI)W\big)
                                      \ge\gamma.                   \tag{2}
$$
We show there is a positive old subspace $P'$ for which $(v,w)\mapsto\pi(v+Tw)$ is injective on $(P')^2$.

Write $\Psi(v,w)=\pi(v+Tw)$. Every enlarged subspace $Z\subseteq W^2$ invariant under all diagonal old maps has
$$
                r_x(\Psi Z)\ge\gamma
                     \quad\text{on the support of }Z.             \tag{3}
$$
Indeed matrix units force the same binary relation in each of the $d$ coordinate pairs. By [classification of invariant enlarged labels](ENLARGED-CENTER.md#3-the-center-and-the-invariant-labels) on countably many central pieces the binary relation is zero, full, the horizontal axis, or a graph $(-aw,w)$ with $a\in K$. This gives (3), including for uncountable $K$ since there are only countably many pieces.

Choose a constant $0<\delta<\gamma/2$ and an old subspace $P$ of constant rank $\delta$. For $u\in\mathcal A$ put
$$
                 M_u(v,w)=\Psi(uv,uw)\qquad (v,w\in P).
$$
We claim $\sup_u r(\operatorname{im}M_u)=2\delta$. If not, let $\beta>0$ be the deficit. Choose $u$ within $\epsilon>0$ of the supremum. Put $H=\ker M_u$, $R=\operatorname{im}M_u$ and $Z_0=\Psi^{-1}R$. Then $r(H)\ge\beta$. The rank-increase inequality for $M_u+qM_a$ gives
$$
                  g(Z_0)\le\epsilon,\qquad
       g(Z)=\sup_{a\in\mathcal A}\left[r(Z+aH)-r(Z)\right],         \tag{4}
$$
where the action is diagonal. In fact the quotient by $Z_0$ is measured by $\Psi$ modulo $R$.

Take the largest minimizer $Z$ of $\lambda r(Z)+g(Z)$ on enlarged labels of $W^2$ with $\lambda=\sqrt\epsilon$. To recall the argument of [the relative commutator proof](COMMUTATOR.md#2-an-invariant-relation-between-the-two-graphs), the suprema for finitely many arguments can be approached simultaneously by rational pencils of old maps. Thus $g$ is submodular by applying the fixed-map inequality for a sum and an intersection using the same map. It is continuous by the uniform rank variation bound. The [summable near-minimizer argument](GAP.md#3-the-minimizing-relation-can-be-taken-invariant) gives the largest minimizer. Old units preserve it by the change of variable in the supremum. Every old matrix is a sum of units, so it is invariant under diagonal $\mathcal A$.

Using $a=1$ and comparing with $Z_0$ gives
$$
         r(H)-r(H\cap Z)\le g(Z)\le\epsilon+2d\lambda .
$$
Comparison with $Z\cap Z_0$ and submodularity give
$$
       \lambda\big(r(Z)-r(Z\cap Z_0)\big)
            \le g(Z\cap Z_0)-g(Z)\le g(Z_0)\le\epsilon .
$$
But $r_x(R)\le2\delta$ everywhere. By (3) the latter rank difference is at least $(\gamma-2\delta)$ times the measure of the support of $Z$. Hence $r(Z)\le 2d\sqrt\epsilon/(\gamma-2\delta)$. This contradicts $r(H)\ge\beta$ as $\epsilon$ decreases. The claim follows.

Choose a near-full $M_u$ with $r(H)<\delta/3$. In $P$ take an old complement $P_0$ to the sum of the two coordinate projections of $H$, possible by old transversality as in [the state-space argument](CONTROLLED.md#1-a-pencil-identity-on-old-subspaces). It has positive rank since that sum has rank at most $2r(H)$. Now $M_u$ is injective on $P_0^2$. The old subspace $P'=uP_0$ has the required property.

## 3. The exchange that attains the bound

Call an old $X$ independent if $r(X+TX)=2r(X)$. Its profile is at most $b$ since each scalar $a$ preserves $X$ and $X+(T-aI)X=X+TX$. Choose an inclusion-maximal independent old $X$ using increasing rank limits on chains as in [the old proof](CONTROLLED.md#8-a-maximal-independent-pair-of-subspaces-for-any-old-operator). Put $Y=X+TX$, an enlarged label. On the support of $W/Y$ we must have
$$
                       \operatorname*{ess\,inf}_{a\in K}
                               r_x(\pi(T-aI)W)=0.                   \tag{5}
$$
Otherwise (2) holds on a positive event for some $\gamma$, so Section 2 produces an old $P'$ enlarging $X$ independently. This contradicts maximality.

Equation (5) supplies a countable central paste $\lambda$ of $K$-scalars with $(T-\lambda I)W\subseteq Y$. Indeed choose a countable list of constants approaching the essential infimum by finite minima as in [the commutator proof](COMMUTATOR.md). At a point with $r_x(W/Y)>0$, at most one distinct constant in that list can have quotient rank less than half of $r_x(W/Y)$, since the difference of two constants is a unit. The selected value therefore gives rank zero. Take $\lambda=0$ elsewhere. This argument uses a countable list, so all inequalities hold on a common conull set. The paste preserves every old label.

Set $D=T-\lambda I$, $u(x)=r_x(X)$ and $\delta(x)=b(x)-u(x)$. Then
$$
               DW\subseteq Y=X\oplus DX,\qquad
                      r_x(X\cap DW)\ge\delta .
$$
The second inequality follows since $DX$ has profile $u$ and $DW$ has profile at least $b$. Although $X\cap DW$ need not contain a positive old subspace, choose an old $X_1\subseteq X$ of profile $u-\delta$ with
$$
                        X_1+(X\cap DW)=X.
$$
Indeed take an old complement to $X\cap DW$ inside $X$ and enlarge to the desired profile. This is possible because $\delta\le u$, which follows from $DW\subseteq Y$ and $r_x(DW)\ge b$.

Put $Y_1=X_1+DX_1$. We have $DW+Y_1=Y$ by the choice of $X_1$ and $DX\subseteq DW$. Thus the maps
$$
                     W\to W/Y,\qquad W\xrightarrow{D} W/Y_1
$$
both have local ranks at least $2\delta$, since $d-2u\ge2\delta$ and the second rank is precisely $2\delta$. Section 1 supplies one old $P$ of profile $2\delta$ on which both maps are injective. Therefore $P$ is disjoint from $Y$, and $DP$ lies in $Y$ and is disjoint from $Y_1$. The subspace $X_1+P$ is independent for $D$ and hence for $T$, with profile $u-\delta+2\delta=b$. Replace $X$ by this subspace.

## 4. An old square-zero maximizer

Choose an old complement to $X$ in $W$ and let $p$ project onto it along $X$. The enlarged image $pTX$ has profile $b$. By old transversality choose an old map from that complement into $X$ taking $pTX$ isomorphically onto $X$. Compose with $p$ to get $J$. Then $JW=X$, $JX=0$ and $JTX=X$.

On $X$ the commutator $[T,J]$ maps onto $X$. On $TX$ its image modulo $X$ maps onto $(TX+X)/X$. Thus its rank profile is at least $2b$. Conversely every old map $a$ commutes with every constant $k\in K$, so $[T,a]=[T-kI,a]$ has rank at most twice the rank of $T-kI$ and at most $d$. This proves (1). $\square$
