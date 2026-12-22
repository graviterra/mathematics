# Graviterra | What a recorded history costs

[Main theorem](formal/TetraStereo/Gaussian/ScalarSignalRecovery.lean) · [Limiting cost](formal/TetraStereo/Gaussian/ScalarSignalLimit.lean) · [Proof guide](INDEX.md)

A single readout recovers the whole real degree curve by optimization. Its cost depends only on the subspaces the readout produces as the operator varies. The same rule works at every length $q\ge1$.

## The experiment

Let $D$ be a rank-closed rational diagram in the arithmetic function model. Use $r$ for rank. Let $U$ have an arithmetic graph, preserve $D$ and avoid all old quotient coincidences. The shear satisfies these hypotheses. Let $X$ have an arithmetic graph and preserve $D$. Take a finite old relation $P\subset W^I$ and coordinate projections $B,A:W^I\to W^J$, $L:W^I\to W^K$. For each additive operator $T$ define
$$
 F(T)=\{Lv:v\in P,\ Av=T Bv\},\qquad S_T=rF(T).
$$
An operator on a tuple acts separately in each coordinate. The rank $S_T$ is used at arithmetic assignments. Write $h=r(BP)$ for the input charge.

For $m\ge1$, let $H_m(F)$ be the least old predicate containing
$$
 (y,Ty,\ldots,T^{m-1}y)\qquad (T\text{ preserving }D,\ y\in F(T)).
$$
The set of assignments here includes **every additive preserver**, even if its graph is external. Take the old hull jointly over them. The cost is
$$
 C(F)=\sup_{m\ge1}\{rH_m(F)-mS_U\}.
$$
Two presentations that give the same response subspace at every preserving assignment have the same cost. Equal numerical scores at just $U$ and $X$ do not enter this definition as a substitute for those subspaces.

## The two identities

Put $b_m=rH_m(F)$. Then
$$
 0\le b_m-mS_U \nearrow C(F)\le h,\qquad
 b_{m+1}-b_m\searrow S_U.
$$
For every finite readout type $K$ and every real $q\ge1$,
$$
 \boxed{\quad |K|G_X(q)=
   \max_{F\text{ with readout }K}\big\{q(S_X-S_U)-C(F)\big\}.\quad}
$$
In particular $G_X$ is the maximal net gain for **one** recorded coordinate. The family of experiments and their costs are independent of $q$. One may optimize using all old parameters. The maximizing experiment can be taken to impose a single old constraint on a finite list of consecutive values and to record its first entry.

Consequently $q\delta_X\le1$ exactly when $q(S_X-S_U)\le C(F)$ for every one-coordinate readout. The original presentation gives the further estimate
$$
 q(S_X-S_U)\le h+\min\{|J|,|K|\}G_X(q).
$$
The last formula is one-sided. The estimate with $|J|$ alone holds for the absolute value as well. See [the smaller width](formal/TetraStereo/Gaussian/ScalarSignalBound.lean) and [the two-sided input bound](formal/TetraStereo/Gaussian/ScalarRealCalibration.lean).

## Why one input charge suffices

Chain $m$ witnesses $v_j\in P$, requiring $Av_j=Bv_{j+1}$ and every $Av_j\in BP$. The possible lists of readouts form an old relation $R_m$. For $y=Lv\in F(T)$ use $v,Tv,\ldots,T^{m-1}v$ as witnesses. Thus $H_m\subseteq R_m$.

Let $E_U=P\cap\ker(A-UB)$. The rank of all chains is at most $h+m rE_U$. For the induction let $D_m$ be the possible first inputs of an $m$-chain. Both $A$ and $B$ map its possible predecessor witnesses into $D_m$, since one may delete the first or the last step of a chain. The predecessor residual $A-UB$ therefore takes values in $D_m$. Its kernel costs at most $rE_U$. When the predecessor vanishes the remaining chain starts at zero, which subtracts exactly $rD_m$. These two input terms cancel. The one-step case uses $BP$.

Chains whose entire readout vanishes have rank at least $m\,r(E_U\cap\ker L)$. Indeed they include all true $U$-histories starting there. The column inequality for $U$ pays their full $m$-fold rank. Subtracting this gives
$$
 mS_U\le b_m\le rR_m\le h+mS_U.
$$
The lower bound applies the same column inequality to $H_m$. See [paths](formal/TetraStereo/Gaussian/ScalarSignalPath.lean), [rank accounting](formal/TetraStereo/Gaussian/ScalarSignalAccounting.lean), [trace](formal/TetraStereo/Gaussian/ScalarSignalTrace.lean) and [cost](formal/TetraStereo/Gaussian/ScalarSignalCost.lean).

The prefix of $H_{m+1}$ is exactly $H_m$ by minimality. Its suffix lies inside $H_m$ by preservation. Projecting a zero-prefix fibre to its suffix gives an injection into the preceding fibre. Hence the increments of $b_m$ decrease. They cannot drop below $S_U$ by the lower bound for arbitrary lengths. The upper bound then gives the two limits above. [Old hulls and projections](formal/TetraStereo/Gaussian/ScalarSignalHull.lean)

## Where equality comes from

Write $q=m+t$ with $m\ge1$ integral and $0\le t\le1$. The charge of $H_{m+1}$ is $(1-t)b_m+t b_{m+1}\le C(F)+q S_U$. This constraint accepts every $X$-history of a recorded value in $F(X)$. By the definition of the optimal fractional column gain,
$$
 q S_X-C(F)-q S_U\le |K|G_X(q).
$$

Conversely take any old relation $P$ on $m+1$ consecutive values. Use the prefix and suffix as $B,A$, and the first entry as $L$. Then $H_{m+1}(F)\subseteq P$. The residual $A-UB$ on this hull takes values in $H_m(F)$, and its kernel injects by first projection into $F(U)$. Thus $b_{m+1}-b_m\le S_U$. Both inequalities force equality, and all later increments equal $S_U$. In particular
$$
 C(F)=b_m-mS_U,\qquad
 C(F)+qS_U=(1-t)b_m+t b_{m+1}
 \le (1-t)r(BP)+t rP.
$$
The score at $X$ is exactly the rank of the successful $X$-histories in $P$. Taking a maximizing $P$ proves attainment. [Exact terminal cost](formal/TetraStereo/Gaussian/ScalarSignalExact.lean) · [Existence of optimizers](formal/TetraStereo/Gaussian/ScalarRealMaximum.lean)

The limits above use integer lengths $m$. In Lean, the index $n$ counts transitions, so $n+1$ is the number of entries. No assertion about the minimum number of hidden coordinates in a presentation is needed.
