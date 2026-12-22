# A sharp commutator formula for the old maps in the enlarged ring

**Graviterra · Gaussian flags and reconstruction · Written proof**

Use the notation and hypotheses of [ENLARGED-CENTER](ENLARGED-CENTER.md). In particular $A$ is the old graph ring, $C$ the enlarged graph ring, and the relative commutant is the countable measurable pastings of $K$-scalars. For any distinguished matrix $D$ write $\ell(D)$ for its image rank and $h_D$ for its local image rank function on the chamber, so $\ell(D)=\int h_D$. For a label $L$ write $h_L$ for its local rank. All ranks in formulas over a positive central restriction can be normalized to mass one.

For $T\in C$ define two measurable functions up to null sets by
$$
    s=\operatorname*{ess\,inf}_{k\in K}h_{T-k},
    \qquad
    \Delta=\operatorname*{ess\,sup}_{a\in A} h_{[T,a]},
    \qquad [T,a]=Ta-aT.
$$
The essential extrema are those in the order of measurable functions modulo null sets, even when the indexing sets are uncountable.

**Theorem.**
$$
 \boxed{\qquad
       \Delta=\min(1,2s)\quad\text{almost everywhere}.
 \qquad}                                                         \tag{1}
$$
In particular, letting $d$ be the distance in image rank to the relative commutant $C\cap A'$,
$$
         d=\int s,\qquad
         \sup_{a\in A}\ell([T,a])=\int \min(1,2s),\qquad
         d\le\sup_{a\in A}\ell([T,a])\le 2d .                      \tag{2}
$$
Only commutators with **old unary operators** are used. No maximizer for the commutator is assumed.

The integral identities with the separate essential extrema follow by finite measurable pasting. Indeed the essential supremum of a bounded family is the increasing limit of a sequence of finite maxima. Choose finite maxima approaching the supremum of their integrals and take cumulative maxima. The limit dominates each member almost everywhere, since adjoining it cannot increase the limiting integral. Apply the same argument to negatives for the infimum. Finite maxima for the commutator are attained pointwise by a single old operator using the corresponding central partition. The analogous choices for minima of scalar distances are allowed in the relative commutant. Every countable pasting still has distance profile at least $s$.

For each $k\in K$, $[T,a]=[T-k,a]$, so $\Delta\le\min(1,2s)$. It remains to prove the reverse inequality on the events $\{\Delta\le1-\gamma\}$ for $\gamma>0$. Work throughout on one such event of positive measure with normalized ranks. All uses of [old transversality](NONAMBIENT.md) and of the invariant-label theorem hold on this restriction by localization.

## 1. Two orders of rank increase

Choose $a\in A$ with $\int \Delta-\ell([T,a])<\eta$ where $\eta>0$. Write
$$
      M=[T,a],\quad H=\ker M,\quad R=\operatorname{im}M,
          \qquad h_H=1-h_M\ge\gamma .
$$
Choose a reflexive generalized inverse $M^*$ of $M$, and put $\pi=1-MM^*$, a projection with kernel $R$. The star here denotes only a chosen generalized inverse. For every $b\in A$ set $B_1=[T,b]$. Then
$$
 \ell(\pi B_1|_H)\le2\eta,\qquad
 \ell(\pi B_1 M^* B_1|_H)\le3\eta.                                \tag{3}
$$

For $j=2,3$ use the block lower bidiagonal matrix with $j$ copies of $M$ on the diagonal and $B_1$ on the subdiagonal. Its rank is at most $j(\ell(M)+\eta)$. To see this, add $i q B_1$ to diagonal block $i$, $0\le i<j$. At any rational $q\ne0$ the scalar bidiagonal matrix with diagonal $i q$ and subdiagonal ones is diagonalizable over $\mathbb Q$. Hence the perturbed rank is $\sum_i\ell(M+i q B_1)$, at most the asserted bound by the choice of $a$. The rank at zero is at most the supremum of these ranks by the rational pencil inequality of [SPECIALIZATION §2](SPECIALIZATION.md).

Write $h=r(H)$ and $\omega=\ell(\pi B_1|_H)$. The two-block kernel has rank $2h-\omega$, by projecting to the first variable. This gives the first inequality in (3). For three blocks any solution satisfies
$$
     x_0\in H,\quad x_1=-M^* B_1 x_0+v,\quad v\in H,
        \qquad \pi B_1 M^* B_1 x_0\in\pi B_1 H.
$$
The rank of the possible first coordinates is at most $h-\ell(\pi B_1M^*B_1|_H)+\omega$. The kernel of this coordinate projection has rank $2h-\omega$. Adding gives the second inequality of (3).

## 2. An invariant relation between the two graphs

Let $G$ be the graph of $T$. In the enlarged binary label space put
$$
             L=G|_H,\qquad X_0=G+(0\oplus R),
             \qquad g(Y)=\sup_{b\in A}\bigl(r(Y+bL)-r(Y)\bigr),
$$
where $b$ acts diagonally. The quotient by $X_0$ is read by $(v,w)\mapsto\pi(w-Tv)$. Thus $g(X_0)\le2\eta$ by (3).

Put $\lambda=\sqrt\eta$ and choose the largest minimizer $Y$ of
$$
                            \lambda r(Y)+g(Y)
$$
over the complete enlarged binary label space. This is the same minimization as [NONAMBIENT §2](NONAMBIENT.md), with the source $L$ now enlarged. In detail, for any finite list of arguments the suprema in $g$ can be approached simultaneously by taking successive rational pencils between candidate maps. At each step the ranks of the restrictions from $L$ into the respective quotients approach at least the better endpoint along distinct rational parameters by the pencil inequality. Thus the supremum is submodular by simultaneous approximation for a sum and an intersection. It is continuous by the uniform rank bound for changing $Y$. Adding the modular rank term preserves submodularity. The summable near-minimizer argument of [GAP §3](GAP.md) supplies the largest minimizer. Old units preserve the objective by change of variable in the supremum, hence preserve $Y$. Every old operator is a sum of units, so $Y$ is invariant under diagonal $A$.

We have two estimates, in opposite directions,
$$
 \begin{aligned}
     r(L)-r(L\cap Y)&\le g(Y)\le 2\eta+2\lambda=:e_1,\\
     r(Y)-r(Y\cap X_0)&\le 2\eta/\lambda=:e_2 .
 \end{aligned}                                                     \tag{4}
$$
The first follows by using $b=1$ and comparing the objective to its value at $X_0$. For the second compare to $Y\cap X_0$. By submodularity
$$
  \lambda\big(r(Y)-r(Y\cap X_0)\big)
      \le g(Y\cap X_0)-g(Y)\le g(X_0)-g(Y+X_0)\le2\eta .
$$

By [ENLARGED-CENTER §3](ENLARGED-CENTER.md) the relation $Y$ is piecewise one of zero, full, vertical, or the graph of some $k\in K$. Choose the indicated scalar on the graph pieces and zero elsewhere, giving $k\in C\cap A'$. Put $D=T-k$. Then
$$
          \alpha:=\ell(D|_H)\le e_1+e_2/\gamma,
           \qquad
          \beta:=\ell(\pi D)\le e_2+e_1/\gamma.                    \tag{5}
$$
Indeed on graph pieces the first defect in (4) is exactly the rank of $D|_H$, and the second is exactly the rank of $\pi D$. On the zero and vertical pieces $L\cap Y=0$ so the first defect bounds the rank of $D|_H$ and the total measure of those pieces is at most $e_1/\gamma$. On the full pieces the second defect is the codimension of $X_0$, with profile $h_H\ge\gamma$. It bounds $\ell(\pi D)$ there, and the measure of those pieces is at most $e_2/\gamma$.

## 3. Testing the second-order term by one old map

Set $F=D M^* D$. Since $B_1=Db-bD$, expansion of the second inequality in (3) gives for every old $b$
$$
                      \ell(\pi b F b|_H)\le 3\eta+\alpha+\beta.    \tag{6}
$$
In fact replacing $\pi B_1$ by $-\pi b D$ costs at most $\beta$ and replacing $B_1|_H$ by $D b|_H$ costs at most $\alpha$. The same $b$ occurs twice.

We claim
$$
               \sup_{b\in A}\ell(\pi b F b|_H)
                      \ge\int\min(h_H,h_F)\ge\gamma\,\ell(F).     \tag{7}
$$
Choose an old projection $p$ of profile $\min(h_H,h_F)$ by [old rank selection](COMPLEMENTS.md). Its rank is $m$, say. Since $h_\pi=h_H$, the old transversality theorem of [NONAMBIENT §3](NONAMBIENT.md), applied to the image of $p$ and separately to the targets $\ker\pi,\ker F$, gives an old $w=wp$ with
$$
                       \ell(\pi w),\ \ell(Fw)>m-\epsilon.
$$
For these simultaneous inequalities one combines separate choices by a rational pencil as in Section 2. With the target $\ker p$ now use the same theorem for $H$ and $\operatorname{im} Fw$ to find an old $v=pv$ with
$$
                      \ell(v|_H)>m-\epsilon,\qquad
                      \ell(vFw)>m-2\epsilon.
$$
For the second estimate the profile of $\operatorname{im} Fw$ is at most that of $p$. With $b=wv$ we have the composite
$$
              \pi b F b|_H=(\pi w)(vFw)(v|_H)
$$
through two copies of the rank $m$ summand. Its rank is at least $m-4\epsilon$ by rank-nullity. Letting $\epsilon$ tend to zero proves the first inequality in (7). The second uses $h_H\ge\gamma$ and $h_F\le1$.

Conversely $\ell(M^*D)\ge \ell(D)-\beta$ since $D=MM^*D+\pi D$. The image of $M^*$ is complementary to $H$ and has rank $\ell(M)$. The rank of $D$ there is at least $\ell(D)-\alpha$. Applying the two maps in succession therefore gives
$$
                         \ell(F)\ge 2\ell(D)-\ell(M)-\alpha-\beta.
$$
From (5)–(7) we conclude
$$
              2\int s\ \le\ 2\ell(D)
               \le \ell(M)+\alpha+\beta+
                              (3\eta+\alpha+\beta)/\gamma .
$$
As $\eta$ tends to zero at fixed $\gamma$, the error tends to zero. Thus $2\int s\le\int\Delta$ on the restricted event. Since $\Delta\le2s$ already, equality holds there almost everywhere. Letting $\gamma$ decrease along a sequence proves (1), including the remaining part where $\Delta=1$.

## 4. Sharpness and a local uniqueness statement

For an old idempotent of constant local rank $0<\theta\le1/2$, the best scalar distance is $\theta$ everywhere. Indeed the choices $0,1$ give $\theta,1-\theta$, while every other constant gives distance one by splitting the idempotent. This attains the upper factor two in (2). For the other factor, take an old decomposition into $n\ge2$ equal pieces with distinct rational scalars on the respective pieces. Then $s=1-1/n$ and $\Delta=1$, proving sharpness as $n$ increases.

On the event $\Delta<1$ there is a unique nearest measurable scalar with error profile $s=\Delta/2$. To see this choose a countable list of constants whose distance profiles have infimum $s$ almost everywhere, as in the proof of (2). Select on each piece the first with distance below $1/2$. Two distinct constants cannot both have distance below $1/2$ on a positive event since their difference has full rank there. Thus this selected scalar realizes the infimum almost everywhere on that event, and uniqueness follows by the same argument for countable pastings.

## 5. The center and intermediate scalar families

For any subset $J\subseteq K$ let $A_J$ be the algebra generated by $A$ and the division subring of $K$ generated by $B\cup J$. Write $K_J=\{k\in K:kc=ck\ (c\in J)\}$. Then $C\cap A_J'=L^0(X;K_J)$ by the first identity in [ENLARGED-CENTER](ENLARGED-CENTER.md), checking each positive constant piece individually. The preceding equations (1) and (2) hold with $A_J,K_J$ in place of $A,K$, and with distance to $C\cap A_J'$.

Indeed the upper bound uses precisely commutation with $A_J$. In Sections 1 and 2 take the candidate maps in $A_J$. Invariance of the largest minimizer under units still implies diagonal invariance under all of $A_J$, because the old algebra and the indicated division subring are generated by their units. In particular the binary label is invariant under $A$, so all its graph pieces are graphs of $K$-scalars. Invariance under the additional named units forces each such scalar on a positive piece to be in $K_J$. This is the only change to (5). Section 3 uses only old maps for the lower bound, which remain available in $A_J$, and (6) holds for all of them. This proves the claim.

Taking $J=K$ computes distance to the center and gives
$$
       \operatorname*{ess\,sup}_{a\in C} h_{[T,a]}
       =\operatorname*{ess\,sup}_{a\in A\otimes_B K} h_{[T,a]}
       =\min\left(1,\ 2\operatorname*{ess\,inf}_{k\in Z(K)}h_{T-k}\right).
$$
The first equality follows by squeezing, since every constant from $Z(K)$ is central in $C$. For commutative $K$, even the supremum over $A$ alone equals the full supremum, including after integration or restriction to any old central event.
