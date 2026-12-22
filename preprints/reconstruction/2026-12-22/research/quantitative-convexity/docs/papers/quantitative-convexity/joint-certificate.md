# One layer of measurements can certify a protected mixture

**Graviterra · Quantitative convex geometry**

On each word a different rival can be the one that blocks a candidate. The theorem below turns those separate answers at **one length** into one set of mixture weights. These weights keep working under every allowed change. The amount a rival must win by depends on its own variation across the tests.

## What the finite comparison has to show

Let $f_1,\ldots,f_m\in\mathbb R^d$ be the rival profiles and $y$ the candidate, with $d,m\ge1$. A finite set of weight displacements $\delta_e\in\mathbb R^m$ contains zero. Each displacement has coordinate sum zero. At radius $r\ge0$, a probability vector $p$ protects $y$ if every

$$
p'=p+r\delta,\qquad \delta\in\operatorname{conv}\{\delta_e\},
$$

is a probability vector with $\sum_i p'_i f_i\ge y$ coordinatewise.

First compute the [reserves and transformed rows](mixture-fibers.md#3-how-much-can-the-weights-move)

$$
h_i=\max_e(-\delta_{ei}),\quad H=\sum_i h_i,\quad
v_j=\max_e\left(-\sum_i\delta_{ei}f_{ij}\right),\qquad
F_i=(1-rH)f_i+r\left(\sum_l h_l f_l-v\right).
$$

Assume $rH\le1$. For each $i$ let $R_i$ bound the difference between the largest and smallest entries of **$F_i-y$**. Take any $a>0$ and choose $C$ satisfying

$$
4aC\ge \log m+d\log\cosh a+a\sqrt d .
$$

**Theorem.** Fix any integer $N\ge1$. Suppose each nonnegative integer vector $q$ with $\sum_j q_j=N$ has at least one rival $i$ satisfying

$$
q\cdot F_i\ge q\cdot y+R_i C.
$$

Then some $p$ protects $y$. A constant difference row costs zero. The test uses the transformed rows and the buffer is in total scores.

**More generally**, replace $R_i C$ in the hypothesis by any real $b_i$. There exists a probability vector $w$ such that the center $p=rh+(1-rH)w$ protects the target with entries

$$
\boxed{\quad y_j+\sum_i w_i\frac{b_i-R_i C}{N}.\quad}
$$

The same $w$ determines the shift and the center. Positive shifts certify extra margin. Negative shifts quantify the loss. The formula includes $rH=1$.

## Why the same weights work

Write $F_i-y=R_i V_i+c_i\mathbf 1$ with $V_i$ of range at most one. For $R_i=0$ take $V_i=0$. Given a real probability vector $z$ on the probes, [simultaneous rounding](margin-entropy.md#why-the-lower-bound-holds) supplies one integer word $q$ of sum exactly $N$ with $V_i\cdot(q-Nz)\le C$ for **every** $i$. The constant terms cancel because $\sum_j(q_j-Nz_j)=0$. Pick the rival promised on this word. Then

$$
N z\cdot(F_i-y)\ge b_i-R_i C.
$$

Consequently every nonnegative direction, after normalization, has a supporting row in the table with entries $F_{ij}-(b_i-R_i C)/N$ attaining at least the candidate's value. [Convex separation](../../../TetraStereo/Replication/FiberDual.lean) gives a probability $w$ whose mean of these adjusted rows dominates $y$. Transferring the adjustment to the target and using the [center formula](../../../TetraStereo/Replication/Fiber.lean) proves the assertion.

The [Lean proof](../../../TetraStereo/Replication/JointCertificate.lean) is in `Replication.Joint`. The declarations `normalize`, `frequency`, `mixture`, `protected_surplus` and `certificate` give the steps above. This is a sufficient finite test. The exact support characterization for all directions is in [the mixture note](mixture-fibers.md).
