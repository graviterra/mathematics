# Thirteen rivals and the lift to higher dimensions

**Graviterra** · Independent composition

[Guide](CONVEXITY.md) · [Score generator](checks/thirteen.py) · [Four-probe data](checks/four-probes-seven.json) · [Six-probe data](checks/six-probes-59.json) · [Sharp rank examples](NEAR-PARITY.md)

The number $2^d-d$ is sharp under either of two additional hypotheses, [sufficiently many independent first wins](NEAR-PARITY.md) or [successive parallel slices](PROJECTIONS.md#3-successive-splits-into-two-levels). **It is false as a general upper bound.** The smallest dimension of failure is four, and the first failure in that dimension is at seven copies.

**Theorem.** If $d\ge4$ and $N\ge\max(9,2d-2)$, or $(d,N)=(4,7)$, then
$$
 \boxed{2^d-d+1\le J(d,N)\le H(d,N)\le 2^d-2.} \tag{1}
$$
The lower construction has exactly $2^d-d+1$ necessary rivals. Its only nontrivial implication at $N$ disappears at $T=N+1$. It has exactly $d-3$ winning count vectors at $T$. They are linearly independent. The scores can be chosen to be nonnegative integers. This leaves a gap of at most $d-3$ in (1) at smaller budgets. See the [sharp upper bound attained at later budgets](CEILING.md) and the [rank tradeoff](FRONTIER.md). For $d=4$ the [exclusion at seven](FOUR-PROBES.md) gives $J(4,7)=H(4,7)=13$.

We give a direct construction. For a count vector $v$ each row is a linear **gain** of the root over one rival. The root wins strictly when all gains are positive. We ensure a strict blocker on every nonempty old word. Each rival has a private count vector where its own gain is negative and all other gains are positive. Hence the rival wins there even against all other labels together. These private vectors and the first wins prove the claims about the entire closure. To turn gains into ordinary scores take the root score in each column to be the largest of zero and all the gain entries there. Subtract each gain row from the root.

## 1. Four probes in two signed coordinates

Use the lattice of $(x,y,g,h)\in\mathbb Z^4$ with
$$
 g\equiv x+y\pmod 2,\qquad h\equiv x\pmod 2.
$$
Equivalently take arbitrary integers $(x,y,z,w)$ and set $g=x+y+2z$, $h=x+2y+2w$. We work on the **whole lattice**, including signed coordinates. Write $T=2k+\epsilon$, where $\epsilon\in\{0,1\}$. Use $k\ge4$ when $\epsilon=0$ and $k\ge5$ when $\epsilon=1$. The cost is
$$
 c=(k-1)g+h+\epsilon(h-x)/2 .
$$
In the free coordinates $(x,y,z,w)$ this is $(k,k+1+\epsilon,2k-2,2+\epsilon)$.

Use the following thirteen gains. Each sign ranges independently over $+1,-1$. A sign in a private vector matches the sign in its row. Each private vector makes the indicated gain strictly negative and all other gains strictly positive, by direct substitution.

| Number | Gain | Private vector $(x,y,g,h)$ |
|---:|---|---|
| 1 | $4h-g$ | $(0,0,2,0)$ |
| 2 | $2g+h-4\sigma x$ | $(\sigma,0,1,1)$ |
| 2 | $5g-h-3\sigma x$ | $(\sigma,0,1,3)$ |
| 2 | $3g+h-6\tau y$ | $(0,\tau,1,2)$ |
| 2 | $4g-h-\tau y$ | $(0,\tau,1,4)$ |
| 4 | $(g+3h-2\sigma x-5\tau y)/2$ | $(\sigma,\tau,2,1)$ |

The last gain is integral by the two parity conditions. All private costs lie between one and $T-1$. The highest costs in the six lines are respectively $2k-2$, $k+\epsilon$, $k+2+2\epsilon$, $k+1+\epsilon$, $k+3+2\epsilon$ and $2k-1+\epsilon$.

**Why there is only one first win.** Suppose all gains are nonnegative. Adding the two restrictions on each absolute value gives $|x|\le g$ and $|y|\le g$. Also $g/4\le h\le4g$. If $g=0$ the point is zero. For $g=1$ a nonzero $x$ forces $h=2$, incompatible with its parity. A nonzero $y$ forces $h=3$, incompatible with $x=0$. The two zero coordinates violate the parity of $g$.

At $g=2$, $h=1$ is impossible. Both $x$ and $y$ would be odd, while $2|x|+5|y|\le g+3h=5$. For $h=2$ both are even and the table forces $x=y=0$. The point
$$
 q=(0,0,2,2)
$$
has cost $T$ and is a strict win. For $h\ge3$ cost exceeds $T$ since $|x|\le2$. Finally at $g\ge3$ the even-exit cost is at least $3(k-1)+1>2k$ and the odd-exit cost is at least $3(k-3/2)+3/2>2k+1$.

Thus **the only nonzero lattice point of cost at most $T$ satisfying even the weak comparisons is $q$**. The proof also excludes negative costs. This fact about the entire lattice is useful in the lift.

## 2. Turning the lattice into ordinary counts

All matrices in this section act on the free coordinates $(x,y,z,w)$. For $T=8$ take
$$
 A_8=\begin{pmatrix}0&0&1&0\\0&1&0&1\\1&1&1&0\\3&3&4&1\end{pmatrix}.
$$
Its determinant is $-1$ and its row sum is the cost. It sends the private vectors to nonnegative counts and $q$ to $(1,1,1,5)$. This proves the seven-copy example.

For $T\ge10$ put $f=(1,1,2,0)$, $b=(1,1,1,1)$, and use the following rows.

| Exit | $a$ | $e$ |
|---|---|---|
| Even | $(1,1,3,0)$ | $(2,3,2,1)$ |
| Odd | $(1,2,1,1)$ | $(1,2,2,1)$ |

Take $A$ with rows
$$
 f,\quad b,\quad a,\quad e+(k-5+\epsilon)f.
$$
The determinant is $-1$ for even exits and $1$ for odd exits. The row sum is the required cost. All four fixed forms $f,b,a,e$ are strictly positive at every private vector and at $q$, by substitution. Unimodularity ensures that each integer count vector has an integral preimage. Compose the gains with the inverse change of variables. This preserves integrality and all the comparisons of Section 1.

## 3. The lift with the exit time held fixed

Suppose $n$ probes have integer gain rows $G_i$, strictly positive private count vectors and a nonempty list $W$ of strictly positive first wins of cost $T$. Maintain the stronger invariant that on all of $\mathbb Z^n$ the only nonzero points of coordinate sum at most $T$ with every $G_i\ge0$ are precisely $W$. The gains there are all strictly positive. Take $T>2n$.

Add a variable $r$ and give $(p,r)\in\mathbb Z^n\times\mathbb Z$ cost
$$
 \sum_j p_j+B r,\qquad B=T-n.
$$
Fix $q_0\in W$. Replace each gain by $G_i(p)+a_i r$, where
$$
 a_i=1+\max\left(G_i(q_0),\sum_j\max(0,-G_i(e_j))\right).
$$
It is positive at $r=1$ on the entire binary cube. For every proper subset $S\subsetneq[n]$ add one gain
$$
 F_S(p,r)=2T\sum_{j\notin S}p_j+2\sum_{j\in S}(r-p_j)-r.
$$
Use the old private vectors at $r=0$ and the new ones $(\mathbf1_S,1)$. They have cost at most $T-1$. At each new private vector the corresponding row has value $-1$, and each other new row has value at least one. On the old private vectors and old wins at $r=0$ the new rows are positive because at least one coordinate lies outside $S$, all are positive integers and the total is at most $T$.

**No unintended wins.** Let all gains be nonnegative and the cost at most $T$.

* For $r=-s<0$, each $G_i(p-sq_0)\ge s(a_i-G_i(q_0))>0$, but the sum of these shifted coordinates is at most $T-sn<T$, impossible.
* For $r=0$ the old invariant applies.
* For $r>0$, $F_\varnothing\ge0$ gives $\sum_j p_j>0$. As $2B>T$, we have $r=1$. If $S=\{j:p_j\ge1\}$ were proper, then $F_S\le-1$. Thus all entries are at least one. Their sum is at most $n$, forcing $p=\mathbf1$. This is a strict win of cost $T$.

The new list of wins is exactly $(W,0)$ together with $(\mathbf1,1)$. Its rank increases by one. The number of rivals increases by $2^n-1$.

## 4. Keeping all words physically available

Fix the desired final dimension $d>4$ and $T\ge\max(10,2d-1)$. Perform the lift for $n=4,\dots,d-1$. After the last lift use counts $(p_1+(B-1)r,p_2,\dots,p_n,r)$. They are nonnegative on the listed witnesses. For each earlier lift use
$$
 (p_1+r,\dots,p_{n-1}+r,\ p_1+2r,\ p_n-p_1+(B-n-1)r).
$$
Both maps have the desired total cost and are unimodular. In the second, subtract the first output from the penultimate one to recover $r$, then solve by subtraction. Compose gain rows with the inverse at every stage.

We check positivity before every further lift. When $r=0$ the last coordinate decreases by the first, which itself stays fixed. The base last coordinate has a strictly positive remainder plus $(\lceil T/2\rceil-5)$ times the first. This permits at least $d-5$ such subtractions. For a new witness with $r=1$ and binary $p$, the first output is at most two and the last is at least $T-2n-2$. Before the last lift there are at most $d-n-2$ more subtractions and
$$
 T-2n-2\ge2(d-n-2)+1.
$$
Every other entry stays positive. This proves that the required physical counts exist at every step.

The final number of rivals and rank of the first wins are
$$
 13+\sum_{n=4}^{d-1}(2^n-1)=2^d-d+1,\qquad 1+(d-4)=d-3.
$$
This proves the lower bound and its additional claims. The upper bound follows from the [missing parity theorem](NEAR-PARITY.md). ∎

## 5. A comparison at fixed probes and budget

At six probes and ten copies, both tables have an immediate exit at eleven.

| Table | Necessary rivals | Distinct first winning count vectors | Linear rank | Largest score |
|---|---:|---:|---:|---:|
| [Two-layer construction](checks/six-probes-ten.json) | 58 | 5 | 5 | 238 |
| [Lift from thirteen](checks/six-probes-59.json) | 59 | 3 | 3 | 733 |

The 58-rival example attains $m+\operatorname{rank} W=63$. The second uses one more rival, with $m+\operatorname{rank} W=62$. Its strict first wins are

| Counts at cost eleven | Root | Best rival | Margin |
|---|---:|---:|---:|
| $(2,2,2,2,3,0)$ | 552 | 548 | 4 |
| $(2,2,2,3,2,0)$ | 552 | 546 | 6 |
| $(6,1,1,1,1,1)$ | 1,241 | 1,231 | 10 |

The margins are totals. The [generator](checks/thirteen.py) checks all 8,007 old counts and all 4,368 next counts. It also checks every private comparison. The lift theorem is a written proof. The score tables provide exact finite certificates. The earlier [linear bound on the size of scores](INTEGER-TABLES.md) concerns different constructions.
