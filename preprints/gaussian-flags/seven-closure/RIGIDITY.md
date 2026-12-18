# Ordinary tensor flips rule out every nonconstant local seed

**Written theorem.** Consider a finite rational seed as in [the gluing test](previous/GLUING.md) with these additional assumptions on its linear maps.

* The axes are copies of a graded space $V$ with the ordinary tensor product $V^{\otimes 3}$. Scores may have arbitrary spacings and arbitrary multiplicities, including at the bottom. $P,Q,R$ are the individual upper flags.
* $S,T$ are ordinary tensor flips. The shear $X=X_{12}\otimes I$ is local on the first two factors. The braid and involution are equalities of maps.

Then $X$ preserves every individual degree in the pair, hence $D=XP=P$. Pair independence of $P,D$ forces the common score law to be constant. The obstruction occurs **before** testing $TG=G$.

The exterior example uses signed flips. More general actions that transport the axes as flags need not act by ordinary flips or by a local shear. The proof uses an actual positive degree step at which the shear first moves, so it does not directly cover continuous limits or approximate versions of the preliminary identities.

## 1. The triangular part has commuting coefficients

Use $S,X$ also for the two-factor operators. Write $V=\bigoplus_s V_s$, with scores $s$. The two signs of the full total imply that $X$ preserves each pair shell of constant sum. Since $XQ=Q$ it cannot lower the second degree, so it cannot raise the first degree. The braid applied to $Q$ gives $SD=D$.

For $d\ge0$ let $\mathcal A_d$ consist of operators $c$ on $V$ with $cV_s\subseteq V_{s+d}$ for all $s$ and
$$
              (c\otimes I)D^u\subseteq D^u
$$
for every threshold $u$. Write $\mathcal A=\bigoplus_{d\ge0}\mathcal A_d$. This is a unital algebra. By $SD=D$ the same containment holds for $I\otimes c$.

Every second-leg entry of $X$, in a homogeneous basis of its first leg, belongs to $\mathcal A$. Indeed $F$ is $D$ on legs two and three by the ordinary flips. Thus $XF=F$ on three legs gives the required containment for each entry. Its degree equals the drop in first degree.

Let $H$ be the block diagonal part of $X$ in first scores. It lies in $\operatorname{End}(V)\otimes\mathcal A_0$, preserves both degrees, and satisfies $H^2=I$ by triangularity. Put $U=XH$. Then $UP=D$, $U$ has identity diagonal, and every second-leg entry of $U$ is in $\mathcal A$.

For $c\in\mathcal A_d$, the operator $U^{-1}(I\otimes c)U$ preserves all upper first cuts by invariance of $D$. It raises the second degree by at least $d$ since both $U$ and $U^{-1}$ preserve upper second cuts, and raises total degree by exactly $d$. Thus it cannot change the first degree. Its diagonal blocks are those of $I\otimes c$ since $U$ has identity diagonal. Consequently
$$
                [U,I\otimes c]=0.
$$
The same argument with $c\otimes I$ gives $[U,c\otimes I]=0$ for $c\in\mathcal A_0$. In particular every second-leg entry of $U$ is **central** in $\mathcal A$.

## 2. The first transfer is a commutator

Suppose $U\ne I$. Let $b>0$ be the smallest nonzero second-degree increase in its off-diagonal blocks, and write $U_b$ for that component, of bidegree $(-b,b)$. Fix a nonzero homogeneous second-leg entry $a$ of $U_b$. Since $a$ is central in $\mathcal A$ and all second-leg entries of $X$ belong to this algebra, $X$ commutes with $I\otimes a$.

The operator $J=X(a\otimes I)X$ is symmetric under the flip. Indeed $SX=XSXS$ and $XS=SXSX$ give
$$
 SJS=XSX(I\otimes a)XSX=X(a\otimes I)X.
$$
Set $W=H(a\otimes I)H$, of bidegree $(b,0)$. Then $J=UWU^{-1}$. Its component of bidegree $(b,0)$ is $W$. Its component of bidegree $(0,b)$ is $[U_b,W]$, since the first transfer of $U^{-1}$ is $-U_b$ and two positive transfers would exceed $b$. By symmetry
$$
                         SWS=[U_b,W]. \tag{1}
$$

## 3. A partial trace contradiction

Write $U_b=\sum_i L_i\otimes z_i$ using linearly independent second coefficients in the center of $\mathcal A$. Since $U$ commutes with $c\otimes I$ for every $c\in\mathcal A_0$, so does $U_b$. Thus $[L_i,c]=0$ for all $i$. Also $W=\sum_j M_j\otimes r_j$ with $r_j\in\mathcal A_0$. Multiply (1) by $c\otimes I$ and take the ordinary partial trace on the first leg. The right side is
$$
 \sum_{i,j}\operatorname{tr}\big(c[L_i,M_j]\big)z_i r_j=0
$$
by centrality of $z_i$ and cyclicity of the trace. The flip on the left gives $\sum_j\operatorname{tr}(c r_j)M_j=0$ for every $c\in\mathcal A_0$.

Choose the expansion of $W$ with linearly independent $M_j$. Then all $r_j$ lie in
$$
 \mathcal R=\{r\in\mathcal A_0:\operatorname{tr}(cr)=0
                        \text{ for all }c\in\mathcal A_0\}.
$$
This is a two-sided ideal by cyclicity. It is proper since $\operatorname{tr}(I)=\dim V\ne0$ over the rationals. But $H\in\operatorname{End}(V)\otimes\mathcal A_0$, so
$$
             a\otimes I=HWH\in\operatorname{End}(V)\otimes\mathcal R .
$$
Applying a linear functional that sends $a$ to one on the first factor puts $I$ in $\mathcal R$, a contradiction.

Thus $U=I$, and $X=H$ preserves both grades. The conclusion uses only the preliminary symmetries and $XF=F$ to prove $D=P$. It needs the pair law only in the final step. A score independent of itself is constant.
