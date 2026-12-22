# The sharp cost of generalized convex shellings on fixed labels

**Graviterra** · Quantitative reconstruction

Let $P$ be $n$ labelled points in $\mathbb R^d$. For a finite auxiliary set $Q$ with $P\cap\operatorname{conv}Q=\varnothing$, the generalized convex shelling is
$$
 C_Q(A)=P\cap\operatorname{conv}(A\cup Q),\qquad A\subseteq P .
$$
We charge one unit per auxiliary point. Call a realization separated when the two *full hulls* are disjoint. A target is a label $x$ whose membership in $C_Q(A)$ we want to know for every $A$. The answers about a set of targets are the corresponding columns of the closure table.

**Theorem 1.** Fix $d\ge2$. Uniformly in $1\le r\le n$, the worst minimum cost of reproducing the answers for $r$ targets on the same placement of $n$ labels is
$$
 \boxed{\Theta_d(r n^{d-2})}.
$$
The order holds under all of the following choices.

* We can require the replacement to use a subset of the supplied auxiliaries, or allow arbitrary new auxiliary positions.
* We can range over separated input realizations and insist on separated outputs, or use ordinary shellings.

In particular, a single target costs order $n^{d-2}$, and the complete closure costs order $n^{d-1}$. Already in three dimensions the two costs are linear and quadratic respectively. The constants depend on the dimension. This theorem is about *a prescribed placement*. An abstract geometry can have other placements.

The previous Graviterra construction in [the fixed-points note](prior/auxiliary-dimension.md) gave $m^k$ independently priced bits in dimension $k+2$ with one fixed target and grouping many tests. Below, the same number of bits costs dimension $k+1$ when we can vary the target. Each query is a single closure entry. The upper bound explains exactly what changing the target bought.

## 1. A stronger simultaneous pruning lemma

Put
$$
 B(n,D)=\sum_{j=0}^{\max(0,D-2)}
 \binom nj\max(2,D+1-j).
$$
For $D\ge2$ this is $O_D(n^{D-2})$.

**Lemma 2.** Let $L_1,\ldots,L_n$ and $(a_p)_{p\in Q}$ be linear forms on a real vector space of finite dimension $D$. There is $S\subseteq Q$ of size at most $B(n,D)$ preserving, for *every* $c\in\mathbb R^n$, feasibility of
$$
 c_i L_i(v)\ge0\quad(1\le i\le n),
 \qquad a_p(v)>0\quad(p\in Q).
$$
The same $S$ preserves feasibility when any of the label tests are made strict. Coefficient zero on a weak test omits that test.

**Proof.** Take an inclusion-minimal subset preserving all weak questions and henceforth denote that subsystem by $S$. On a subspace $W$, call $p\in S$ active if some weak question has a solution in $W$ after deleting $p$, and none in $W$ with the whole of $S$. Every member is active on the original space. We bound their number.

1. If there is no $v\in W$ satisfying the strict auxiliary system alone, take one deletion witness $v_p$ for each active $p$. They are affinely independent. Otherwise an affine dependence splits into a common convex combination supported on two disjoint nonempty sets of indices. For each $a_j$ one of the two representations avoids $v_j$, so $a_j$ is strictly positive on the common point. This is impossible. There are at most $\dim W+1$ active indices.
2. If the strict auxiliary system has a solution $w$ and $\dim W\le2$, move each deletion witness along $w$ until $a_p=0$. Initially $a_p\le0$ and all other auxiliaries stay positive. Three such vectors evaluated on the corresponding three forms would give a $3\times3$ matrix with zero diagonal and strictly positive off-diagonal entries. Both terms in its determinant are positive, contradicting rank at most two. Thus at most two are active.
3. Otherwise take a witness $v$ for an active $p$ with weak question $c$, and a solution $w$ of the strict auxiliary system. Some $c_i L_i(w)<0$, since otherwise $w$ solves the whole question. Go from $v$ along $w$ to the first impending label violation, that is, the minimum of $c_i L_i(v)/(-c_i L_i(w))$ over negative slopes. At that time all weak inequalities still hold and all the other auxiliaries are strictly positive. The same index is active on a proper cut $W\cap\ker L_i$. Time zero is allowed.

Continue separately for each active index. After $j$ proper cuts the subspace has dimension $D-j$ and is indexed by an *unordered* subset of $j$ distinct labels. There are at most $\binom nj$ such subspaces. The first two cases stop the descent by $j=\max(0,D-2)$. Summing their bounds proves the claim.

For the strict version start with any solution for the retained subsystem. Add a sufficiently large positive multiple of a weak solution for the whole auxiliary family, using the same signed weak conditions. This preserves every strict label sign already achieved and makes all auxiliaries strictly positive. ∎

## 2. Returning to convex hulls

A point outside a finite convex hull can be strictly separated from it. For a single target $x$ use the $d$-dimensional dual and take the tests $f\mapsto f(p-x)$. Require strict positivity on the premises and auxiliaries. For all labels at once use the $(d+1)$-dimensional space of affine functions with tests $f\mapsto f(p)$. In this affine chart ask for a negative value at the target, positive values on the input labels and all auxiliaries, and ignore the remaining labels. In either description the strict version of Lemma 2 preserves every separation and hence every required membership answer. If input and target overlap, membership is automatic.

For $r$ targets take the union of the $r$ individual subsystems. Adding back any other original auxiliaries cannot change an answer that already agrees with the full family. We get the explicit upper bound
$$
 |S|\le\min\big\{|Q|,\, rB(n,d),\, B(n,d+1)\big\}.
$$
The first two bounds hold even for targets outside $P$. Taking subsets also preserves separation. This proves the upper half of Theorem 1.

## 3. A rational grid of individually readable bits

Set $k=d-1\ge1$ and $m\ge1$. Use the following $6km+2$ labels, writing a point of $\mathbb R^{k+1}$ as $(y,h)$.
$$
 0,\qquad p_{i,s}=e_i/s^2\quad(1\le i\le k,\ 1\le s\le 3m),
 \qquad z_v=e_{k+1}/(1+v)\quad(0\le v\le3km).
$$
For $u\in\{1,\ldots,3m\}^k$ put $|u|=\sum_i u_i$. Read the single bit
$$
 H_Q(u)=\mathbf1\{z_{|u|}\in\operatorname{conv}(\{0,p_{1,u_1},\ldots,p_{k,u_k}\}\cup Q)\}.
$$
Define $F_u(y,h)=(1+|u|)h+\sum_i u_i^2 y_i$.

**Lemma 3.** The bit is one exactly when some $(y,h)\in\operatorname{conv}Q$ has $y_i\le0$ for all $i$ and $F_u(y,h)\ge1$.

**Proof.** A convex representation of the target uses a positive total weight on $Q$ because of the last coordinate. Group those weights into a single point and scale so that its coefficient is one. The horizontal coordinates force weights $-u_i^2 y_i$ on the axis points, and the last coordinate forces weight $F_u(y,h)-1$ on the origin. Conversely, these nonnegative weights and weight one on $(y,h)$ give the target after normalization. ∎

Use centres $t_i=3a_i+2$ indexed by $a\in\{0,\ldots,m-1\}^k$. For any set $B$ of centres, choose
$$
 Q_B=\{q_t:t\in B\},\qquad
 q_t=\frac{((-1/t_i)_{i=1}^k,2)}{2+|t|}.
$$
These points are separated from the full label hull by the first coordinate. Each rational coordinate has bit length $O(\log(2km))$. The whole construction rests on
$$
 \boxed{1-F_u(q_t)=\frac{\displaystyle\sum_i(u_i-t_i)^2/t_i}{2+|t|}} .
$$
The right side vanishes exactly at $u=t$. Linearity gives $H_{Q_B}(u)=\mathbf1\{u\in B\}$ on the whole grid. In particular this fixed placement supports at least $2^{m^k}$ distinct closures.

## 4. Why an arbitrary replacement must pay for each centre

**Theorem 4.** Let a competing finite $Q$ make at most $s$ mistakes in the indexed bits $H(u)$ prescribed by $B$. Then
$$
 |Q|\ge\max(0,|B|-s).
$$
Omitting up to $s$ of the supplied auxiliaries attains this bound with separation. The lower bound uses no assumption about the competing set beyond finiteness. For $s=0$ the minimum cost of reproducing the *full closure* is also $|B|$.

**Proof.** The neighbourhoods $\{t\}\cup\{t\pm e_i\}_{i=1}^k$ are disjoint. At most $s$ of the selected centres have an erroneous answer in their neighbourhood. At any remaining centre the bit is one and all $2k$ neighbours are zero. We will find a distinct actual auxiliary point for each such centre.

First, every witness $(y,h)$ of Lemma 3 at the centre has $h>0$. If $y_i=0$, the upward neighbour would score $F_t(y,h)+h>1$ at the very same witness. Hence every witness has **strictly** negative horizontal coordinates.

Next, by linearity some $q\in Q$ has $F_t(q)\ge1$. It too must have all horizontal coordinates strictly negative. Otherwise the segment to a witness in the auxiliary hull meets a first horizontal-coordinate wall while retaining score at least one and all horizontal coordinates nonpositive. This contradicts the previous paragraph. This step prevents convex mixtures of unrelated auxiliaries from lowering the cost.

Finally, writing this $q=(y,h)$, we have $F_t(q)>F_{t\pm e_i}(q)$ for each $i$. The consecutive differences in coordinate $i$ are
$$
 h+(2u_i+1)y_i,
$$
strictly decreasing in $u_i$. They can change from strictly positive to strictly negative at just one integer peak. Thus each $q$ identifies at most one centre. The desired injection and the error bound follow. Removing centres causes errors only at the removed indices by the displayed square identity. ∎

The error convention counts individual tested closure entries. For $s>0$ the theorem makes no assertion about the number of other entries of the complete closure table that might change.

## 5. Interpolating between one and all targets

Take $m=\lfloor(n-2)/(6k)\rfloor$ for $n$ large, and pad the labels to $n$ by distinct points in the nonnegative orthant. Extra labels do not enter the tests. There are $L=k(m-1)+1$ possible centre totals. For $r\ge3$, take the $\ell=\min(L,\lfloor r/3\rfloor)$ totals supporting the largest numbers of centres. Choose those targets together with the immediate predecessor and successor of each total. This uses at most $r$ targets. Take all centres with the selected totals. The neighbourhood proof still applies and their number is at least
$$
 \frac{\ell}{L}m^k=\Omega_d(rn^{d-2}).
$$
Add arbitrary targets to reach exactly $r$.

For $r=1,2$ one target suffices for the order claim. If $k=1$ take a single centre, which cannot be hit with the empty auxiliary set. If $k\ge2$, keep one most populous total and use only that target. Guard every centre $t$ in the slice by the tests at $t+e_i-e_j$ for all $i\ne j$. No guard is a centre. If a clipped witness has $y_i=0$, transfer a unit from any other coordinate $j$ to $i$. The height term is unchanged, and the change in score is $(1-2t_j)y_j\ge0$. This contradicts the missed guard. The previous segment argument therefore still supplies an actual auxiliary with every $y_i<0$.

Such a point cannot have two strict peaks on this slice. For two distinct centres $u,v$ of equal total take $u_i<v_i$ and $u_j>v_j$. Add the score changes for moving $u$ by $e_i-e_j$ and $v$ by the reverse move. The sum is
$$
 2(1+u_i-v_i)y_i+2(1+v_j-u_j)y_j\ge0.
$$
Strict peaks would give two negative changes. This proves the lower bound $m^k/L=\Omega_d(n^{d-2})$ for one target and completes Theorem 1. The slice neighbourhoods are also disjoint, so the same argument tolerates $s$ errors with an additive loss of at most $s$ centres. ∎

## 6. Evidence and context

The [pruning formalization](lean/TetraStereo/Replication/PruneGeometry.lean) checks the three finite upper bounds, including the reduction from strict separation. Its dependencies prove [the weak and signed systems](lean/TetraStereo/Replication/PruneSigns.lean) (the mixed weak and strict version is a written consequence) and [the descent and count](lean/TetraStereo/Replication/PruneFlats.lean). The [grid formalization](lean/TetraStereo/Replication/TangentGrid.lean) checks the label budget, square identity, separation and supplied answers. [The error theorems](lean/TetraStereo/Replication/TangentErrors.lean) include the sharp indexed error law, full-closure minimum and family cardinality. Theorem 1 as an asymptotic statement, including the pooling and equal-total exchange argument in Section 5, is a written deduction. See [replay instructions](lean/README.md).

The representation theorem of [Kashiwabara, Nakamura and Okamoto](https://doi.org/10.1016/j.comgeo.2004.05.001) allows the ambient dimension to grow. The pruning problem here starts with an existing realization in fixed dimension. All costs above refer to that dimension. For the variant allowing an entirely new placement, see [Moving the labels](MOVING-LABELS.md).
