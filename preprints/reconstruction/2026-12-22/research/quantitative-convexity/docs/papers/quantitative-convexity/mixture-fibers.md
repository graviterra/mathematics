# When a finite budget misses the largest possible win

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**A sharp bound, all directions of equality, and stability of the mixture certificate**

Suppose a candidate cannot beat a finite list of rivals on any affordable word. How close is the candidate to being dominated by a single mixture of those rivals? And can that mixture still work if its weights move?

The first answer depends on how much each rival falls short across the tests. With positive integer test costs and budget $N$, the sharp divisor is **$N+1$**. At equality with a positive loss, the winning direction, scaled to cost $N+1$, must be a word with **some test used exactly once**. Conversely every such word can occur. Each test used needs its own rival. The second answer gives an explicit change of the score table that accounts for all the allowed changes of weights at once.

These statements extend the common-mixture interpretation of independent composition. The earlier within-row range estimate in *How much margin can a finite experiment miss?* uses a different normalization. Here each rival is charged only for its shortfalls, and tests can have unequal costs.

## 1. One mixture from all affordable words

Write $y_j$ for the candidate score on test $j$, $f_{ij}$ for rival $i$'s score, and $t_j\ge1$ for the integer test cost. The rival set is finite and nonempty, the test set finite, and all scores are real. A word is a nonnegative integer vector $b$. Define
$$
 M(c)=\max_i c\cdot f_i,\qquad
 B_i=\sum_j (y_j-f_{ij})_+,\qquad B\ge\max_i B_i.
$$
Assume $N$ is a nonnegative integer and
$$
 t\cdot b\le N\quad\Longrightarrow\quad b\cdot y\le M(b).
$$

**Theorem.** A single probability vector $p$ satisfies
$$
 \boxed{\quad y_j\le\sum_i p_i\left(f_{ij}+t_j\frac{B_i}{N+1}\right)
       \quad\text{for every }j.\quad}
$$
In particular $y_j-t_j B/(N+1)\le\sum_i p_i f_{ij}$. For every real direction $a\ge0$ with $t\cdot a=N+1$,
$$
 a\cdot y-M(a)\le B. \tag{1}
$$

**Proof.** Round every *positive* entry of $a$ strictly down to the preceding integer, even when the entry is integral. Keep zero entries at zero. The integer cost of the result $b$ is strictly below $N+1$, so some rival $i$ blocks the word. Each remainder belongs to $[0,1]$. Hence
$$
 a\cdot(y-f_i)\le (a-b)\cdot(y-f_i)\le B_i.
$$
This proves (1). It also gives a supporting inequality at $a$ for the table with the allowances added, since $a\cdot t=N+1$. Every nonzero nonnegative direction can be scaled this way. If the convex hull of the adjusted rows missed $y+\mathbb R^J_{\ge0}$, compact separation would give a linear functional strictly smaller on the hull. Its coefficients must be nonnegative since the upper orthant extends arbitrarily far in each coordinate. That contradicts the supporting inequalities. Thus one mixture works.

The [finite bound and sharp example](../../../TetraStereo/Replication/FiberPrefix.lean) use the [separation proof](../../../TetraStereo/Replication/FiberDual.lean). The direct normalized bound is `gap_bound` in [the equality module](../../../TetraStereo/Replication/FiberEquality.lean).

**Sharpness at every $N\ge1$.** Use two tests of cost one, target zero, and rows
$$
 (0,-1),\qquad (-1,N-1).
$$
Both deficits equal one. The first row blocks words omitting the second test. The second row blocks every other affordable word. With weight $u$ on the second rival, a common allowance $e$ must satisfy $u\le e$ and $1-Nu\le e$. Thus $e\ge1/(N+1)$.

## 2. The exact set of directions of equality

Suppose $B>0$. The [inverse theorem](../../../TetraStereo/Replication/FiberEquality.lean) gives the following classification under the hypotheses of Section 1.

* If (1) is tight, $a=x$ is an integer vector, with $x_k=1$ for some $k$. At a fixed table there is at most one such direction of cost $N+1$.
* Each $j$ with $x_j>0$ requires a distinct rival $i(j)$ with $y_j-f_{i(j),j}=B$ and $y_l\le f_{i(j),l}$ for all $l\ne j$.
* Conversely, fix any positive integer costs and any word $x$ of cost $N+1$ having a coordinate equal to one. There is an example with $B=1$ and exactly one rival per occupied coordinate, attaining (1) at $x$.

**Why an integer direction is forced.** If any entry is fractional, ordinary floors give an affordable word with all remainders strictly below one. A blocking rival must have a positive deficit somewhere, since it loses at $a$ by at least $B>0$. Its residual loss would be strictly below $B$.

**Why a unit entry is forced.** Now reduce every positive entry of $x$ by one, obtaining $b$. Take a blocker $i$ at $b$ and put $g=y-f_i$. The whole chain
$$
 B\le x\cdot g\le (x-b)\cdot g\le\sum_j (g_j)_+\le B
$$
is tight. Thus $g$ is nonnegative on the support of $x$ and has a strictly positive entry there. Since $b\cdot g=0$, a strictly positive entry must have been reduced to zero.

**The rivals and uniqueness.** Apply the same chain to $b=x-e_j$ for each occupied $j$. Now the single difference $g_j$ must be $B$, accounting for the full positive deficit of that row. No other coordinate can use that rival. Finally, any convex combination of two attaining directions still satisfies the cost constraint and every lower bound $a\cdot(y-f_i)\ge B$. Two distinct such directions would give a nonintegral one on their segment.

**Realization.** Choose $k$ with $x_k=1$. Use target zero and one rival for each $j$ with $x_j>0$,
$$
 f_j=(x_j-1)e_k-e_j.
$$
Every row scores $-1$ at $x$. A strict win over the $k$th rival requires $b_k\ge1$. The other wins then require $b_j>(x_j-1)b_k$, hence $b_j\ge x_j$. Such a word costs at least $N+1$.

## 3. How much can the weights move?

The **fiber** of a target $y$ consists of probabilities $p$ with $\sum_i p_i f_i\ge y$ coordinatewise. Specify finitely many displacements $d_e$ of the weights, each summing to zero, including the zero displacement. At radius $r\ge0$ a center $p$ must remain in the fiber after adding $r\sum_e q_e d_e$ for **every** probability $q$. In particular, a displacement taking any weight below zero invalidates the center.

For this family $D$ put
$$
 h_i=\max_e(-d_{ei}),\quad H=\sum_i h_i,\quad
 v_j=\max_e\left(-\sum_i d_{ei} f_{ij}\right),\quad
 u=\sum_i h_i f_i-v.
$$

**Theorem.** A center exists if and only if $rH\le1$ and $y$ is dominated by an ordinary mixture of the rows
$$
 F^r_i=(1-rH)f_i+r u.
$$
If that mixture uses weights $w$, take $p_i=rh_i+(1-rH)w_i$. At $rH=1$ the only possible center is $rh$, and it works exactly when $y\le r u$.

Indeed, each probability inequality requires $p_i\ge rh_i$, and each score inequality requires $\sum_i p_i f_{ij}\ge y_j+r v_j$. A maximizing displacement for each constraint witnesses necessity. Linearity gives sufficiency for every mixture of displacements. Removing the required mass $rh$ leaves precisely the free mass $1-rH$. The [center and cap theorems](../../../TetraStereo/Replication/Fiber.lean) handle zero free mass separately.

**Test by words.** Let
$$
 C(c)=\sum_i h_i\big(M(c)-c\cdot f_i\big)+c\cdot v.
$$
The [support calculation](../../../TetraStereo/Replication/FiberDual.lean) gives $C(c)\ge0$ for $c\ge0$. Under the cap, a center exists exactly when
$$
 c\cdot y+r C(c)\le M(c)
$$
for every nonnegative integer word $c$. The transformed maximum is $M(c)-r C(c)$. The [integer criterion](../../../TetraStereo/Replication/FiberPrefix.lean) follows by applying the finite bound at arbitrarily large budgets. If every word through cost $N$ is blocked **on the transformed table**, the shifted target $y_j-t_j B/(N+1)$ has a protected center whenever $B$ bounds the transformed deficits.

**Two successive transformations.** Let $T_{D,r}$ denote the table change just described. Under the respective mass caps, repeating it with the same displacement family gives
$$
 T_{D,s}(T_{D,r}f)=T_{D,r+(1-rH)s}f.
$$
For two families $D,A$, compute $H_D,H_A,u_D,u_A$ on the starting table. The order effect on every row is the same vector,
$$
 [T_{A,s}(T_{D,r}f)]_i-[T_{D,r}(T_{A,s}f)]_i
   =rs(H_Au_D-H_Du_A).
$$
The [composition proof](../../../TetraStereo/Replication/Fiber.lean) uses the zero total of each displacement to cancel the common translation when computing the next score losses. These are identities for successive changes of catalogue. A different model that adds two errors directly to the same center would need a separate analysis.

## Scope and verification

The results use arbitrary finite real score tables and exact observations. The finite allowance uses the sum of positive deficits on **all** tests. It can be large even when the variation within a row is small. The equality classification concerns this particular bound. It does not claim that all actual experiments realize the extremizers.

Lean declarations are under `Replication.Fiber`. All four linked modules passed focused bounded builds and separate kernel replay with identical sources. The 23 endpoint axiom reports listed only `propext`, `Classical.choice` and `Quot.sound`. The direct proof of `classification` pads the realizing table with repeated rows. The construction `realize` and the injection `required_rivals` give the exact number of needed rows without padding.
