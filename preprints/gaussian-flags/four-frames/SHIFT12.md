# A shifted grid on the sum gives an explicit entropy bound

Keep the finite signed hypotheses of [the scale proof](ENTROPY.md), including independence of the three positive scores in every frame and control of both signs of elementary comparisons. For the positive singleton law $\mu$, write $H$ for Shannon entropy in **bits**, $v$ for its variance and $K$ for the number of distinct scores. Then

$$
 D\ge v\exp(-2^{45}-8H)
   \ge e^{-2^{45}}v\,2^{-12H}
   \ge e^{-2^{45}}v\,K^{-12}.
$$

The constant is small but explicit. The argument uses the [two-label entropy estimate](SHIFT.md) and a different second grid. We align it with the first by using the third reading. When two independent scores are nearly equal, both the lower estimate for movement and the upper estimate for its cost diminish. The same probability controls both effects.

Normalize to mean zero and variance one. The zero-variance case is immediate. Until the last step $D$ denotes the normalized error. Write $d$ for normalized rank distance as in [the scale proof](ENTROPY.md). Use $a,b,c$ and $X,Y,Z$ from that proof. Write $\|L\|=\operatorname{rank}(L)/N$.

## 1. Moving the second grid

Put $w=e^{-t}$. Draw a shift $z$ uniformly modulo $w$ and a number $x$ independently with law $\mu$. Form the cell labels
$$
 i=\lfloor(a-z)/w\rfloor,\qquad
 j=\lfloor(a+b-z-x)/w\rfloor.
$$
Let $A,B$ extract the diagonal blocks of $Z$ for $i,j$ respectively, and put $U=ZA$, $V=ZB$. Since $Z$ decreases $a$ weakly and fixes $b$ exactly, both extractions are along triangular orders. In particular $B$ is an involution. We still have $YU=UY$ and $ZUZ=U^{-1}$.

The second grid is no longer fixed exactly by $X$. Write $X_0$ for its diagonal blocks on $j$. Since $X$ fixes $c$ exactly, the rectangle estimate (3) of [the scale proof](ENTROPY.md) gives
$$
 \mathbb E_z d(X,X_0)\le2\sqrt D/w.
$$
Indeed at fixed $c$ the total score differs from $a+b$ by a constant. For each source bin, the rectangle going to later bins is bounded by the mass in the negative coupling crossing the upper boundary upwards. Use the positive coupling for earlier bins at the lower boundary. Sum over all source bins and all blocks of $c$. In either coupling the expected number of boundaries between paired scores equals their absolute difference divided by $w$. Cauchy–Schwarz gives the estimate. This holds for every $x$.

Write $[R,S]=RS-SR$. Since $[X,Z]=0$, we have $\|[X_0,Z]\|\le2d(X,X_0)$. The commutator $[X_0,Z]$ is triangular in the $j$ cells and its diagonal extraction is $[X_0,B]$. Such extraction cannot increase rank, by passing to the associated grading of the image. Thus
$$
 \|[X,V]\|=\|[X,B]\|\le4d(X,X_0).
$$
Conjugation by $XY$ moves $U$ by at most $2d(U,V)+\|[X,V]\|$, by comparison with $V$ and $YU=UY$. Two conjugations give $U^{-1}$. As in (1) of the scale proof, $d(U,U^{-1})=d(U,I)$, so
$$
 d(U,I)\le 4d(A,B)+2\|[X,V]\|.
$$
The layer argument (11) of [the conditional proof](CONDITIONAL.md) applies exactly with $E=I$. It uses only the first grid for both compared labels. Hence
$$
 d(U,I)\ge\Pr(i(a)>i(c))\ge \tfrac12 Q(t),\qquad
 Q(t)=\Pr(|a-c|>e^{-t}).
$$
The last inequality uses the symmetry of the two independent scores. Combining gives
$$
 \mathbb E_{x,z} d(A,B)\ge Q(t)/8-4\sqrt D\,e^t. \tag{22}
$$

## 2. The same difference of two independent scores

Put $F(t)=\bar H_{e^{-t}}(\mu)$, averaging over a uniform shift as in [the shifted-grid proof](SHIFT.md). Condition on an exact value of $b$. The two tests on $Z$ are now grids on $a$ with relative shift $(x-b)/w$. Since $Z$ preserves $b$, ranks add over these blocks. Both grids have width $w$. A row or column of their overlap table has at most two occupied entries. Off-diagonal movement between those entries can occur in only one direction, since $Z$ decreases $a$ and hence both labels weakly. Here the direction for equal $i$ is **decreasing** $j$, which gives the same minimum-of-two-counts estimate as increasing $j$. The conditional law of $a$ is still $\mu$ by independence.

The entropy estimate of [section 1](SHIFT.md) at a fixed relative offset fraction $u$ and uniform common shift is
$$
 J(t,u)=u[F(t-\ln u)-F(t)]+(1-u)[F(t-\ln(1-u))-F(t)].
$$
Terms with coefficient zero are zero. This follows by splitting each grid interval into lengths $uw,(1-u)w$ and averaging their contributions to joint entropy. The expression is symmetric in $u,1-u$. Therefore
$$
 \mathbb E_{x,z} d(A,B)\le \mathbb E_\delta J(t,\{\delta e^t\}),
 \qquad \delta=|b-x|, \tag{23}
$$
where braces denote fractional part. In particular $\Pr(\delta e^t>1)=Q(t)$ exactly.

## 3. The scale integral

The function $F$ is continuous and nondecreasing, with $0\le F\le H$. Indeed for a fixed sample $y$ the entropy average uses minus the base-two logarithm of the probability of its cell. Put $y$ at a uniform relative position in the cell. It now shrinks by inclusion as $t$ increases. Continuity follows by averaging over the relative position, since boundary ties have measure zero at a fixed mesh and the sample law is finite. Also $F(t+1)-F(t)\le2$, since each larger cell meets at most four cells of the smaller mesh. Thus the Stieltjes measure $dF$ has mass at most two on any unit interval.

Suppose $Q(t)\ge q>0$ on $[t_0,\infty)$. For every $T>t_0$,
$$
 \int_{t_0}^T\frac{\mathbb E_\delta J(t,\{\delta e^t\})}{Q(t)}\,dt
 \le H/2+56/q. \tag{24}
$$

To see this write $P(u,z)=u\mathbf1_{u\le z}+(1-u)\mathbf1_{1-u\le z}$ for $0\le u,z\le1$. Then
$$
 J(t,u)=\int_{s>t}P(u,e^{t-s})\,dF(s).
$$
Use Tonelli to interchange the integrals. To replace $1/Q(t)$ by $1/Q(s)$, use $P(u,e^{t-s})\le2e^{t-s}$. The reciprocal $1/Q$ is nonincreasing with total variation at most $1/q$. Each unit of decrease at $r$ costs at most
$$
 \int_{s\ge r}\int_{t\le r}2e^{t-s}\,dt\,dF(s)
 \le 4/(1-e^{-1})<7.
$$
This follows by splitting the $s$ integral into unit intervals. Values at individual jumps have no effect, since $dt$ and $dF$ have no atoms. The total cost is at most $7/q$.

For the remaining integral extend the $t$ range to all $t<s$ inside the integral over $s>t_0$. Substituting $z=e^{t-s}$ gives the kernel
$$
 L(p)=\int_0^1P(\{pz\},z)\,\frac{dz}{z},\qquad p=\delta e^s.
$$
It vanishes at zero. For $p>0$ we have
$$
 L(p)\le \tfrac12\mathbf1_{p>1}+7\min(p,1/p).
$$
For $p\le1$, the first term in $P$ contributes $p$ and the second at most $\ln(1+p)$. For $p>1$, split $[0,1]$ into intervals of length $1/p$ and a final remainder. The first interval and the remainder cost at most $4/p$ together since $P\le2z$. On a complete interval $[a,b]=[k/p,(k+1)/p]$ with $k\ge1$, replace $z$ in $P$ by $b$ and the denominator by $a$. The integral is at most $b^2/(pa)$ since $\int_0^1P(u,b)\,du=b^2$. This exceeds $\int_a^b z\,dz$ by at most $3/p^2$. Summing yields the claim.

Averaging the leading term over $\delta$ gives $Q(s)/2$, cancelling the denominator. For every $\delta>0$,
$$
 \int e^{-|s+\ln\delta|}\,dF(s)\le4/(1-e^{-1})<7
$$
by unit intervals on each side. Hence the kernel error costs at most $49/q$. This proves (24).

## 4. Finishing with an explicit constant

We may assume $D<2^{-36}$ and $D>0$ by [the explicit finite estimate](ENTROPY.md), since larger $D$ already satisfies the claim. Put $t_0=18\ln 2$, $T=\ln(1/D)/2$. Center at a median for the purpose of (6) in [the scale proof](ENTROPY.md). The median-centered second moment is at least one, so a score has probability greater than $2^{-34}$ of being at distance at least $2^{-17}$ from the median. The independent second score lies on the other weak side of the median with probability at least one half in either direction. Thus $Q(t)\ge q=2^{-35}$ for $t\ge t_0$.

Divide (22)–(23) by $Q(t)$ and integrate from $t_0$ to $T$. The integrated error is at most $4/q$ since $\sqrt D e^T=1$. From (24),
$$
 (T-t_0)/8\le H/2+60/q,
 \qquad
 \ln(1/D)\le8H+960/q+2t_0\le8H+2^{45}.
$$
This gives the stated inequalities since $8/\ln2<12$. Restoring variance multiplies the lower bound by $v$.
