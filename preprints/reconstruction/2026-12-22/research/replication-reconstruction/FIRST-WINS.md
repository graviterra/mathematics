# When the first winning words are forced

**Graviterra** · Independent composition

[Parity and rank theorem](NEAR-PARITY.md) · [Verified example](checks/six-probes-ten.json) · [Score generator](checks/first_wins.py)

There is a rigidity statement at equality in the rank bound. The separation proof becomes a direct construction, and for the two-layer example **the entire first winning layer is forced by the private witnesses**.

## 1. No extra inequalities can be needed

Let $V$ be a collection of $m$ old frequencies and $W$ a collection of new count vectors of cost $N+1$, with affine dimension $s$. Suppose $V$ and the frequencies of $W$ satisfy [the prescribed-win criterion](ABRUPT.md#1-allowing-a-specified-winning-word). Their joint convex hull contains no old frequency outside $V$, and each member of $V$ remains extreme. Suppose
$$
 m+s+1=2^d-1 .
$$
For each $p\in V$, **choose any affine gain** negative at $p$, positive at all the other contacts, and positive at the prescribed wins.

Then every old frequency fails at least one of these $m$ strict inequalities. Indeed append a strictly separating cut for every old frequency outside the joint hull, positive on the hull and negative at that frequency. The enlarged list is infeasible on the old grid. In a minimal infeasible sublist each of the original $m$ gains must survive since it alone blocks its own contact. The sublist admits all prescribed wins, so the [first-win rank bound](NEAR-PARITY.md#1-missing-parity-classes) permits at most $m$ rows. Thus the original rows already suffice. The same argument allows zero at a row’s own contact if only weak blockage is required. When each row is strictly negative at its own contact, every old frequency has a strict blocker. To see this, increase all gains by a small positive constant on frequencies while keeping the private values negative. Weak blockage after the increase implies strict blockage before it.

There is a useful geometric reformulation. Every old frequency $y$ outside $V$ makes at least one contact $p$ cease to be extreme when $y$ is added to the joint hull. Otherwise each $p$ can be strictly separated from all the other contacts together with the prescribed wins and $y$, contradicting the previous paragraph.

## 2. Exactly $d-1$ first wins

Use the [even construction](NEAR-PARITY.md#3-even-budgets-and-equality-for-sd-2) with $k=d-1$ and $N=2B$, $B\ge k$. Use its coordinates $(r,z)$ and prescribed wins $(2,e_i)$, $1\le i\le k$. For every choice of rows as above these are the **only** winning count vectors of cost $N+1$.

The first wins cannot increase the affine dimension of the prescribed list, by the rank bound. Thus they all have $r=2$ and $\sum z_i=1$. To see that their parity is also constrained, one must account for the difference between the chosen contacts and the tight contacts of the threshold relaxation.

For these particular witnesses we can argue directly. The cube contacts occupy every pattern with odd $r$. The second group occupies every pattern with even $r$ and at least two odd entries of $z$. The parity of any additional first winner cannot be ruled out by simply averaging it with a chosen contact, since one gain may be negative at that contact. Instead use the following observation.

Every contact can be made tight while keeping **all** winners. Raise its gain by a constant on frequencies just enough to make it zero at its own contact. The rows are still strictly positive at every other contact and every winner. Section 1, with its weak version at the contact, guarantees old infeasibility of these relaxed rows. Now averaging a putative first win with a chosen contact of the same parity contradicts that infeasibility. Parities are preserved and reflected by the integral change of coordinates. An all-even win would contradict minimal cost. Thus exactly one entry of $z$ is odd.

At least one entry of $z$ must equal one. Otherwise each coordinate of $z/2$ is at most zero or at least one. Take the corresponding cube corner $x$, choosing zero in the former case and one in the latter. Its gain on the section $r=1$ is negative at $x$ and positive at each adjacent cube corner. Hence the gain decreases weakly in every coordinate direction pointing outward from $x$. It cannot be positive at $z/2$, a contradiction.

Let $z_j=1$. All other coordinates are even. The midpoint of $(2,z)$ and the prescribed win $(2,e_j)$ is an integral winning count vector, still with coordinate $j$ equal to one. Repeat. All other coordinates of $z$ must be divisible by every power of two, hence zero. This proves the assertion.

## 3. Explicit scores with no search for separating planes

Use homogeneous linear gains on $(r,z)$ as in the [generator](checks/first_wins.py). For a nonzero cube corner $x$, take
$$
 G_x=3\left((k+1)\sum_{i:x_i=1}(r-z_i)+\sum_{i:x_i=0}z_i\right)-r.
$$
The value is $-1$ on its contact. On another cube corner the bracket is at least one. At a second-group point or prescribed exit at least one active term contributes $k+1$ and the other coordinates can subtract at most $k-1$.

For the zero corner use
$$
 G_0=3\sum_{i=1}^k2^{k-i} z_i-r.
$$
The first nonzero entry of every other listed $z$ is positive and dominates the possible negative tail in this weighted sum. For a second-group contact $(2,e_i-\mathbf1_S)$ put
$$
 p_i=-2,\qquad p_j=2k\quad(j\in S),\qquad p_j=-1\quad\text{otherwise},
 \qquad G_{i,S}=(3+4k|S|)r+4p\cdot z.
$$
On the target this gives $-2$. On every other second-group contact the integer dot product increases by at least one. Indeed the unique minimizing positive index is $i$ and one must use exactly $S$ for the negative indices. On a cube corner $p\cdot z\ge-(k+1-|S|)$, sufficient for strict positivity since $|S|\ge1$. On an exit $p\cdot z\ge-2$.

Use zero for the root row, negate the gains for the rivals and translate each physical column to have minimum zero. Section 1 makes this a complete construction, and Section 2 specifies the entire first winning layer.

### The cost of these particular witnesses

Suppose integer scores realize these prescribed strict comparisons. The zero corner's gain has form $Ar+\sum_i c_i z_i$ with $A\le-1$. Its win at $(2,e_k)$ forces $c_k\ge3$. Its wins at the second-group contacts using the entire available tail force
$$
 c_i\ge3+\sum_{j>i}c_j,\qquad c_1\ge3\cdot2^{k-1}.
$$
In the even construction $c_1$ is an actual difference of two scores on the second physical probe. Thus the required range is exponential in $d$ when these witnesses are specified. This need not apply to other witnesses for the same closure. The [linear score bound](INTEGER-TABLES.md) gives asymptotically optimal premise size without specifying these contacts.

## 4. Other budgets, including all sufficiently large odd ones

Keep the entire configuration (3) of [the parity note](NEAR-PARITY.md#2-a-cube-and-a-second-layer) and change the cost to
$$
 Cr+a\sum_i z_i,\qquad C\ge a(k-1)+1,\quad a\ge1,\quad
 \gcd(C,a)=1,\qquad N+1=2C+a,\quad k\ge2 .
$$
First shift $z_i$ to $z_i+r$ for $i\ge2$ to get nonnegative coordinates. Realize the remaining positive primitive cost vector $(C-a(k-1),a,\ldots,a)$ by the [unimodular column operation](FINITE-STABILIZATION.md#1-moving-an-empty-set-of-frequencies-to-a-prescribed-exit-time). All contacts cost at most $N$, since $C+ak\le N$. At height two an affordable point requires $\sum z_i\le0$, as before. At height three the lower bound is $3C+a(2-k)$, since a negative entry requires an earlier positive one. From height four upward the lower bound is $r(C+a(2-k)/2)$ by checking the generators. Both exceed $N$. This proves the same sharp result with the same prescribed first wins, including their uniqueness.

Suitable choices are $a=1$ for even $N\ge2k$, $a=2$ for $N\equiv3\pmod4$ and $N\ge4k-1$, and $a=4$ for $N\equiv1\pmod4$ and $N\ge8k-3$. Thus for every fixed $d\ge3$ and all sufficiently large budgets, $2^d-d$ is the exact largest minimal premise size subject to first wins of affine dimension at least $d-2$. The earlier odd construction in the parity note gives this cardinality at smaller odd budgets without requiring that dimension.

## 5. A six-probe example attaining the bound

Take $d=6$, $N=10$. The [integer certificate](checks/six-probes-ten.json) has 58 rivals, each with its own deletion witness. All 8,007 nonempty count vectors through budget ten are blocked. The largest individual score is 238. Among the 4,368 count vectors at cost eleven there are exactly five strict wins.

| Count vector | Root | Best rival |
|---|---:|---:|
| $(2,1,2,2,2,2)$ | 690 | 674 |
| $(2,0,3,2,2,2)$ | 682 | 666 |
| $(2,0,2,3,2,2)$ | 682 | 672 |
| $(2,0,2,2,3,2)$ | 682 | 678 |
| $(2,0,2,2,2,3)$ | 682 | 681 |

These vectors are affinely independent, with affine dimension four and linear rank five. The bound $58+5=2^6-1$ is attained. This example proves the optimum **under the first-win dimension condition**, while the unrestricted value lies [between 59 and 62](THIRTEEN.md#5-a-comparison-at-fixed-probes-and-budget). The [reproduction instructions](checks/README.md) cover both the private witnesses and the full list of first wins.
