# Every rank on the first winning layer

**Graviterra** · Independent composition

[Guide](CONVEXITY.md) · [Integer Helly and lattice-free pyramids](PYRAMIDS.md) · [Upper bound](NEAR-PARITY.md) · [Maximal premises](CEILING.md) · [Descent](DESCENT.md) · [Score generator](checks/frontier.py)

**Theorem.** Let $d\ge4$, $T\ge9d+21$ and $1\le r\le d$. Among rules with $d$ probes, minimal through $T-1$ and disappearing at $T$, require the winning count vectors at $T$ to have real linear rank at least $r$. The exact largest premise has size
$$
 \boxed{2^d-1-r.} \tag{1}
$$
It is attained by a nonnegative integer table with a convex geometry at every prefix, only that nontrivial rule at $T-1$, identity at $T$, and **exactly $r$ winning count vectors at $T$, linearly independent**. Thus the answer is the same for rank exactly $r$. It is also the same if we ask for affine dimension $r-1$ of the winning vectors. All have sum $T$. The bound concerns rank, which can be smaller than the number of winning vectors. Permutations of letters give the same count vector.

For example with six probes and budget $N=T-1\ge74$, there is a choice of experiment attaining each entry of this table.

| Rank of first winning counts | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Largest minimal premise | 62 | 61 | 60 | 59 | 58 | 57 |

The same theorem holds at $d=3$ for $r=2,3$. For $d=3,r=1$ the maximum is five by the [three-dimensional obstruction](FINITE-STABILIZATION.md). Section 5 gives five with exactly one first win at all $T\ge48$. With two probes the maximum of two is realized at rank one, and rank two is impossible for a delayed first win. Indeed the rank bound would allow at most one rival, against whom a strict win is already possible in a single letter whenever possible at all.

The [rank bound](NEAR-PARITY.md#1-missing-parity-classes) proves the upper part. The number $9d+21$ is a convenient common sufficient exit time, with no assertion of optimality.

## 1. A lift adding one probe and one independent winner

Work first with integer linear forms called gains. At a private vector for a rival its gain is zero and all others are strictly positive. Require that in the **whole signed lattice**, the only strict solutions through total cost $T$ are the specified first wins. The following version of the [one-probe lift](THIRTEEN.md#3-the-lift-with-the-exit-time-held-fixed) needs only these tight signs.

Suppose we have $n$ coordinates and the private vectors and winners are strictly positive coordinatewise. Add a coordinate $h$ with cost $B=T-n$ so the total cost is $\sum_j p_j+Bh$. Take $T>2n$. At $h=0$ keep all old private vectors and wins. At $h=1$ add the full unit cube, its all-ones point a winner, every other corner a private vector.

Choose one old win $q_0$. Extend each old row $g$ to
$$
 g(p)+a_g h,\qquad a_g=1+\max\left(g(q_0),\sum_j\max(0,-g(e_j))\right).
$$
These gains are positive on the new cube. For each proper subset $S\subsetneq[n]$ use the new gain
$$
 F_S(p,h)=T\sum_{j\notin S}p_j+\sum_{j\in S}(h-p_j).
$$
On its own corner it is zero and on all other corners it is positive. At $h=0$ on the old list, the positive coordinates outside $S$ sum to at least one and the sum inside $S$ is at most $T-1$. Thus all private signs and required wins hold.

For a strict solution of cost at most $T$ there are three cases.

* For $h=-b<0$ the old gains are strictly positive at $p-bq_0$, of cost at most $T-bn<T$, impossible.
* At $h=0$ the old property applies.
* At $h>0$ the empty subset gives $\sum p_j>0$. As $2B>T$ we have $h=1$. If the indices of positive entries form a proper $S$, then $F_S\le0$. Otherwise all entries are at least one, so the cost forces the new all-ones point.

Thus the rank goes up by one and the number of rivals goes up by $2^n-1$, preserving equality in the rank bound.

## 2. Keeping the whole construction in physical counts

At the start in dimension $n$ require, for every private vector and winner $p$,
$$
 p_j>0\quad\text{for all }j,\qquad p_n>(d-n)p_1. \tag{2}
$$
Use this map in **every** lift,
$$
 (p,h)\longmapsto
 (p_1+h,\ldots,p_{n-1}+h,\ p_1+2h,\ p_n-p_1+(B-n-1)h).
$$
Its sum is the desired cost. It is unimodular, since subtracting the first output from the penultimate one recovers $h$ and then every other coordinate follows. At $h=0$ the last loses one copy of the first. At $h=1$ the new first is at most two and the last is at least $T-2n-2>2(d-n-1)$. All entries stay positive. Thus (2) holds at the next step. Compose the gain rows with the inverse count map, preserving comparisons and integrality in the signed lattice.

**Every prefix is a convex geometry.** Once dimension $d$ is reached number the rivals $1,\ldots,m$. Use the final gains
$$
 G_i(p)=(mT+1)g_i(p)-i\sum_j p_j.
$$
On nonempty physical words through $T$ this makes zeros strictly negative and preserves every positive comparison by integrality. Each rival has its private strict victory and the first winning vectors are unchanged. In addition no two rivals tie. Their residue difference modulo $mT+1$ has the form $(j-i)\sum p_j$, nonzero with magnitude smaller than that modulus. Use as root score in each column the maximum of zero and the gain entries, then subtract each gain row to obtain nonnegative scores.

All words through $T$ strictly order the labels. If two distinct labels could each replace the other above a family, any word exposing one would have to tie them. This proves anti-exchange at every prefix through $T$. Later the closure stays the identity. Hence every prefix has unique least generators, even in these extremal delayed examples. The [Lean descent file](lean/TetraStereo/Replication/Descent.lean) includes the sign and tie inequalities.

The following starting configurations cover all ranks. Their gains are tight. Each starts at the same $T$ as the final experiment.

| Desired rank | Starting dimension $n$ | Starting rank | Lifts |
|---|---:|---:|---:|
| $1\le r\le d-3$ | $d-r+1$ | 1 | $r-1$ |
| $r=d-2$ for $d\ge4$ | 4 | 2 | $d-4$ |
| $r=d-1$ | 3 | 2 | $d-3$ |
| $r=d$ | 3 | 3 | $d-3$ |

## 3. Rank one from a complete set of parities

Start with the [maximal configuration](CEILING.md) in dimension $n=d-r+1\ge4$. To get tight gains, add to each strict private gain an appropriate multiple of total cost so it vanishes at its own contact, then clear denominators. The [descent](DESCENT.md#2-the-descent) on this lattice proves that the sole strict integral solution of cost at most $T$ is $q$. The argument works for signed inputs as well.

Use the count map of [Section 4](CEILING.md#4-physical-counts-and-the-exit-time). Order $R_3$ first and the row receiving the cost increments last. Write $\delta=T-T_0(n)$. Choose $b=0,7,11$ according as $\delta\bmod3=0,1,2$, using the corresponding single increment and $\gamma=(\delta-b)/3$ copies of $R_3$. As $\delta\ge9(d-n)+9$, we have $\gamma\ge3(d-n)$. The original last row was already strictly positive. This proves (2).

## 4. Two winners in dimension four

Use the four-dimensional slice of [the same table](CEILING.md#1-a-fixed-list-and-a-cube-over-each-entry), but reclassify $p_2$ as a second winner along with $q=p_{30}$. Write $u_0=p_2-q$. For each of the thirteen remaining contacts take its exposing form $F_i$ from [the support table](CEILING.md#2-a-small-projected-calculation), restricted to the slice.

Choose $b\in\{1,2,3\}$ so $c=(T-7b-9)/3$ is integral. Use the four physical rows
$$
 R_3,\quad R_2,\quad R_1,\quad R_4-R_1+(b-1)R_2+(c-1)R_3.
$$
The map is unimodular by subtraction. Its last row is at least $(c-2)R_3$ on all listed points, since $R_1-R_4$ is the second projected coordinate and at most $R_3$. As $c-2\ge(T-36)/3>d-4$, (2) holds. Its total cost $bR_2+cR_3+R_4$ is maximized exactly at $q,p_2$, with value $T$. This follows directly by comparing the fourteen entries.

By [descent with several top points](DESCENT.md#5-consequences-for-the-original-observations), a strict integral solution through $T$ must cost $T$ and have the form $q+ju_0$ for some integer $j$. Two identities from the list give
$$
 4p_6=p_7+p_{12}+(q-u_0),\qquad
 4p_8=p_3+p_7+(q+2u_0).
$$
Thus the gains for 6 and 8 are negative at $q-u_0$ and $q+2u_0$, respectively. By linearity and positivity at both winners, these gains exclude every $j\le-1$ and $j\ge2$. Precisely two independent wins remain.

## 5. Five rivals in dimension three

In coordinates $(x,y,z)$ use the four points $(1,i,j)$ with $i,j\in\{0,1\}$, followed by $(2,1,-1)$. Their corresponding gains, in order $00,10,01,11$ and then the fifth point, are
$$
 2y+z,\qquad 3(x-y)+z,\qquad 3(x-z)+y,\qquad
 2x-y-z,\qquad x+2z .
$$
These have the stated private zeros. Both $(2,1,0)$ and $(2,0,1)$ satisfy all comparisons strictly.

Use cost $Cx+ay+bz$. For the rank-two case take $b=a$ and $C=(T-a)/2$, with $a=1$ for odd $T$, $a=2$ for multiples of four, and $a=4$ for $T\equiv2\bmod4$. Then $C\ge22$ and $\gcd(C,a)=1$. For the special case of rank one with $d=3$ take $a=1$ for odd $T$ and $a=2$ for even $T$, $b=a+1$ and again $C=(T-a)/2$. All five private costs are positive and strictly less than $T$.

Here is a direct check for signed solutions. The first, fourth and fifth strict comparisons force $x>0$. In fact $z>-x/2$ and $y>-z/2$ imply $2x>y+z> -x/4$. For $x=1,2$, integrality gives $z\ge0$. A negative $y$ would force $z\ge3$ and violate the third comparison. Thus $y,z\ge0$ with $y+z>0$. At $x=1$ we would have $y+z=1$, contradicting the second or third comparison. At $x=2$ only $ay+bz\le a$ is affordable, giving exactly the claimed two wins if $a=b$, and only $(2,1,0)$ otherwise.

For $x\ge3$, $2x>y+z$ and $2y+z>0$ give $y>-2x$. If $a=b$, use the stronger $y+z>-x/4$ to get cost $>3(C-a/4)>T$. If $b=a+1$, the cost is $>3(C-a/4-1/2)>T$ using the same bounds.

For rank two with $a=1$ take physical rows $x,\ x+y,\ (C-2)x+z$. For $a=2,4$ choose an integer $u$ with $C-a(u+1)=\pm1$. This exists since $C$ is odd. Take
$$
 x+y,\qquad ux+z,\qquad (C-u-1)x+(a-1)(y+z).
$$
The determinant is $C-a(u+1)$. For $a=1$ the first map has determinant one. Both have the specified total cost. All entries on the list are positive. In the second map the last coordinate is at least $(C-1)x/2$ and the first at most $2x$, so the ratio is at least $(C-1)/4\ge(T-6)/8>d-3$. For $a=1$ the ratio is at least $C-3$. This proves (2). For rank one at $d=3$ use $x,\ x+y+z,\ (C-2)x+(a-1)y+az$, again positive on the required list and unimodular.

## 6. Four rivals and three independent wins in dimension three

We give the full-rank case explicitly. Choose positive integers $A,B,r_0,s_0$ with
$$
 A+B=T,\qquad As_0-Br_0=1,\qquad 2r_0<A,\qquad 2s_0<B .
$$
In coordinates $(x,y,z)$ put
$$
 n=Ax+By,\qquad t=(A-r_0)x+(B-s_0)y,\qquad c=n+(T-1)z .
$$
The change $(x,y)\mapsto(n,t)$ has determinant $-1$. The four gains are
$$
 y+3Tz,\qquad x+3Tz,\qquad n+t,\qquad n-t+z .
$$
Use the private vectors
$$
 e_1,\quad e_2,\quad e_3,\quad e_3+u,\qquad u=(B,-A,0).
$$
They have costs $A,B,T-1,T-1$ and their own gains vanish, with the others strictly positive. Define $v=(s_0-B,A-r_0,0)$, so $(n,t)(u)=(0,1)$ and $(n,t)(v)=(1,0)$. The three independent wins at $T$ are
$$
 e_1+e_2,\qquad e_3+v,\qquad e_3+u+v .
$$
The first two gains there are positive since the negative entries of $u+v$ and $v$ have magnitude at most $T$. The last two gains follow from the displayed change of coordinates. Independence follows since the last two vectors have third coordinate one and difference $u$, independent of $e_1+e_2$.

Any strict signed solution with $z<0$ has $x,y>3T|z|$ and costs more than $T$. For $z=0$ both $x,y$ are positive, leaving only $(1,1,0)$. The last two comparisons give $2n+z\ge2$, hence $c\ge1+(T-3/2)z$, ruling out $z\ge2$. For $z=1$ this forces $n=1$ and then $t=0,1$, exactly the stated wins.

**Physical realization.** Choose $h,Y$ with $h+2Y+1=T-1$. Take the three columns
$$
 (A-2r_0,r_0,r_0),\qquad (B-2s_0,s_0,s_0),\qquad (h,Y,Y+1).
$$
Subtracting the second row from the third proves unimodularity. The images of $u,v$ are $(2,-1,-1),(-1,1,1)$. The column sums give $c$.

* For odd $T$ take $r_0=s_0=1$, $A=(T+1)/2$, $B=(T-1)/2$, $Y=2$, and exchange rows one and three. All first coordinates on the list are at most four and last coordinates on $e_3$ and its translates are at least $T-7$. For $e_1,e_2$ and their sum the last-to-first ratio is at least $(T-5)/2$. Thus (2) holds.
* For even $T$ choose the odd number $S$ among $T/2-1,T/2-2$. Then $\delta=T-2S$ is 2 or 4, so $\gcd(S,T)=1$. Choose $1\le r_0<S$ with $Tr_0\equiv-1\bmod S$, set $s_0=S-r_0$, $A=(Tr_0+1)/S$, $B=T-A$. These choices give $As_0-Br_0=1$. Put $\alpha=A-2r_0=(\delta r_0+1)/S$ and $\beta=B-2s_0=(\delta s_0-1)/S$. Both are positive integers, with $r_0/\alpha\ge(S-1)/\delta\ge(T-6)/8$ and $s_0/\beta\ge S/\delta$. Take $h=2$ and $Y=(T-4)/2$. On $e_3$ and its three translates the first coordinate lies between one and four, and the last is at least $Y$. All entries are positive. Every required ratio therefore exceeds $d-3$.

This proves (2) for the last starting case. The table in Section 2 and the lift now give every claimed rank, at the same prescribed exit time. ∎

## 7. Verification scope

The [generator](checks/frontier.py) constructs integer tables directly and checks the private signs, costs, number and independence of the prescribed winners. The [sample audit](checks/frontier.log) tests each starting case and all types of lift. At $d=4,T=57$ the [four separate exhaustive checks](checks/frontier-four.log) also verify the precise first wins and absence of any ties on 521,854 count vectors per table. The [six-probe rank-four scores](checks/six-probes-rank-four.json) give 59 rivals at $N=74$. The exclusion of other first wins at arbitrary dimensions and budgets uses the proofs above. The [formal upper bound](lean/README.md) is independent of those constructions.
