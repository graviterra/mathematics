# Three probes can temporarily require arbitrarily many

**Graviterra** · Independent composition

[Tests and budgets](PROBES.md) · [Avoidance complexes](DUALITY.md) · [A four-probe construction with pair rules](PLATEAU.md)

**Theorem.** For any $k\ge2$ and any integer $r\ge2$ there are three
nonnegative integer probes on $k+2$ labels and an arbitrarily large
integer $H$ such that the observed closure has the following history.

* At budget $H$ it is a convex geometry requiring two probes permanently.
* At every budget $H+1,\ldots,rH$ it is a single convex geometry $J_k$
  requiring **exactly $\lceil2\sqrt{k}\rceil$ probes** permanently.
* At every later budget the closure is still a convex geometry. It
  eventually becomes the identity, which requires two probes permanently.

Only one label can ever enter as a new consequence from budget $H$
onward. On the long middle interval each minimal implication has three
premises. The three-probe construction gives the exact first witnessing
time of every comparison at that root.

Here the permanent cost is $p_\infty$ from [the probe definition](PROBES.md#1-two-resources).
For the temporary geometry itself we get the whole cost curve

$$
 \boxed{p_1(J_k)=k+1,\qquad
 p_N(J_k)=\lceil2\sqrt{k}\rceil\quad(2\le N\le\infty).}
 \tag{1}
$$

Thus the temporary observation has a permanent realization with cutoff
two, using enough probes. The original three-probe design can keep
imitating it over an arbitrarily large multiplicative range of budgets.

## 1. A simplex with one extra vertex joined to all its vertices

Use leaves $A_1,\ldots,A_k,B$ and a root $z$. The only rules adding a
missing label are

$$
 \{B,A_i,A_j\}\longrightarrow z\qquad(i\ne j)
$$

and enlargement of their premises. This is a convex geometry since
only $z$ can enter. The avoidance complex at $z$ is the full simplex
on the $A_i$ together with the $k$ edges $BA_i$. Its first Betti number
is $k-1$. For instance, contract the simplex to a point, leaving two
vertices joined by $k$ edges.

**Lower bound on permanent probes.** Suppose $d$ probes realize these
rules at unlimited budget. Subtract the root scores. On the frequency
simplex $\Delta$ write $b(w),a_i(w)$ for the resulting leaf scores.
Strict comparisons can be made with real frequencies since they survive
rational approximation.

There is a point $w^+$ at which every $a_i$ is negative. Necessarily
$b(w^+)>0$. A negative value would let $z$ beat a forbidden triple.
At zero, a small move toward any point with $b<0$ gives the same
contradiction. For each $i$ there is also a point with both $b<0$ and
$a_i<0$. The segment to $w^+$ meets

$$
 Q=\Delta\cap\{b=0\}
$$

where $a_i<0$. Thus some vertex of $Q$ has $a_i<0$. No point of $Q$
can have two distinct $a_i$ negative, again by a small move toward
$b<0$. These $k$ witnesses require distinct vertices.

If $b$ takes strictly positive, strictly negative and zero values on
$s,t,u$ simplex vertices respectively, then $s,t\ge1$ and $Q$ has
$st+u$ vertices. Indeed they are the zero vertices and the crossings
of opposite-sign edges. A point supported on three or more coordinates
can be moved both ways while preserving the two affine equations.
Consequently

$$
 k\le st+u\le (s+u)t\le\left\lfloor d^2/4\right\rfloor .
 \tag{2}
$$

**A realization with cutoff two.** Put $d=\lceil2\sqrt{k}\rceil$,
$s=\lfloor d/2\rfloor$, $t=d-s$. Give the $d$ coordinates the names
$\ell_1,\ldots,\ell_s,y_1,\ldots,y_t$, with totals $L,Y$ respectively.
Use normalized frequencies, so $L+Y=1$, and write $D=L-Y$. Inject
the $k$ leaves $A$ into the $st$ grid cells. Choose cyclic permutations
$\pi,\rho$ on the row and column indices, allowing the unique permutation
of a singleton. In particular $t\ge2$ and $\rho$ has no fixed point.
Use the scores

$$
 z=0,\qquad b=Y-\tfrac{17}{16}L,\qquad
 a_{ij}=\tfrac78+2D-\ell_i-y_j
          +\tfrac1{16}(\ell_{\pi(i)}+y_{\rho(j)}).
 \tag{3}
$$

Each affine expression on this simplex specifies primitive scores by
evaluation at the vertices. A pure column probe gives $b>0$ and every
$a_{ij}<0$. At equal mass on row $i$ and column $j$ both $b$ and
$a_{ij}$ are negative. Conversely $b<0$ implies $D>-1/33$. If two
distinct cell scores were negative there, the sum of their two
expressions $\ell_i+y_j$ would exceed $7/4+4D$. It is at most
$1+\max(L,Y)=3/2+|D|/2$, since at most one index repeats. This is
impossible for $D>-1/33$.

Every cell leaf wins uniquely at equal mass on row $\pi(i)$ and
column $\rho(j)$. It gets the full bonus, and only this cell does.
If $s\ge2$ its subtracted mass is zero. If $s=1$ its subtracted
mass is $1/2$, which is then the minimum possible for every cell.
Either way its score is positive and $b<0$. The pure column probe
exposes $B$. All these words cost at most two. This proves the second
part of (1) using (2).

At one copy the $k+1$ maximal faces at $z$ require different probes.
For the matching upper bound, they are the copoints at $z$, and every
leaf has just the copoint omitting that leaf alone. Pair the simplex
of all $A_i$ with the copoint omitting $B$. Pair $BA_i$ with the
copoint omitting $A_{i+1}$ cyclically. Each pair is a chain, so the
[chain formula](PROBES.md#4-what-happens-at-one-copy) gives $p_1=k+1$.

## 2. Integer directions separated by a quadratic form

The construction uses just the elementary identity

$$
 u_j+v_j\sqrt{D}=(r+\sqrt{D})^j,\qquad D=r^2-1,\quad j\ge0 .
$$

Here $D$ is a new constant, unrelated to the difference of frequencies
in (3). The integers $u_j,v_j$ satisfy $u_j^2-Dv_j^2=1$.
The $u_j$ increase strictly from $u_0=1$ and $u_1=r$.
For $j\ge1$ the ratios $u_j/v_j$ decrease strictly to $\sqrt D$,
as follows by subtracting and adding the conjugate powers.

For integer counts $a,b\ge0$ define the linear forms

$$
 L_j(a,b)=u_j b-Dv_j a.
$$

For $b>\sqrt D\,a$ every $L_j$ is a positive integer. We will use
the identities

$$
 L_j(v_h,u_h)=u_{|j-h|},\qquad
 L_{2i}+L_{2j}=2u_{j-i}L_{i+j}\quad(i\le j).
 \tag{4}
$$

Both follow by multiplication of the powers and their conjugates.
The key consequence is an exact minimum. For a nonempty set $I$ of
indices between $1$ and $k$, let $i=\min I,\ j=\max I$. Then

$$
 \min_{\substack{a,b\in\mathbb Z_{\ge0}\\ b>\gamma a}}
 \max_{h\in I} L_{2h}(a,b)=u_{j-i},
 \qquad \gamma=\frac{u_{2k+1}}{v_{2k+1}}.
 \tag{5}
$$

Indeed $\gamma>\sqrt D$, so averaging the two extreme forms gives
at least $u_{j-i}$ by (4). Take $(a,b)=(v_{i+j},u_{i+j})$, which
satisfies $b>\gamma a$. Every intervening form is then at most
$u_{j-i}$, with equality at the extremes. This includes $i=j$.

## 3. Three scores and the complete timing formula

Put $U=u_{2k}$. Choose any integer $H\ge4U^4$. A word has three
counts $(a,b,c)$ and length $n=a+b+c>0$. Assign the following scores
on that word, all linear in the counts.

$$
\begin{aligned}
 z&=0,\qquad B=\gamma a-b,\\
 A_i&=\delta_i\big(L_{2i}(a,b)-n/H\big),\qquad
 \delta_i=\frac{v_{2i}}{u_{2i}^2}.
\end{aligned}
 \tag{6}
$$

These specify rational primitive scores. A common positive scaling
clears denominators. Adding a common integer to all labels on each
probe makes every score nonnegative and changes no comparison.

The root beats all $A_i$ at $(1,0,0)$, which also exposes $B$. It
beats $B$ at $(0,1,0)$. For nonempty $I$ with endpoints $i,j$ the
first length at which it can beat $B$ and all $A_h$ for $h\in I$ is

$$
 \boxed{H u_{j-i}+1.}
 \tag{7}
$$

Indeed (5) forces $n/H>u_{j-i}$. Conversely take the minimizing
$(a,b)$ from (5) and use the third coordinate $c$ to reach exactly
that length. This is possible because $a+b\le2U\le H$.

**Exposing all the other leaves.** Write $t_i=v_{2i}/u_{2i}$.
In (6) the score of $A_j$ before its small subtraction is
$t_j b-Dt_j^2 a$. To expose $A_i$ use

$$
 (a,b,c)=(u_{2i},2Dv_{2i},0).
$$

The length is at most $(1+2D)U\le H$, since $U\ge u_2=1+2D$.
The root scores zero and $B$ is negative because
$2Dt_i\ge2D/r>r\ge\gamma$. The leading score of $A_i$ is
$D u_{2i}t_i^2$ and its advantage over the leading score of every
other $A_j$ is

$$
 D u_{2i}(t_i-t_j)^2 .
$$

Both quantities are at least $D u_{2i}/U^4$ because the distinct
positive fractions have denominators at most $U$. The subtracted term
for $A_i$ is at most $(1+2D)u_{2i}/H$, strictly smaller. All other
subtractions are nonnegative. This gives strict exposure by budget $H$.

## 4. Reading the history

Every leaf is free from budget $H$ onward. Thus the root comparisons
alone determine the entire closure, and anti-exchange holds throughout.
The timing formula (7) gives the following exact changes.

* At $H$ the maximal faces at the root are the simplex of all $A_i$
  and the isolated vertex $B$. Two probes suffice. For example, the
  root can beat the $A_i$ on nested initial intervals ending at distinct
  points of $(0,1/3)$ and beat $B$ on $(2/3,1]$ in a two-probe
  frequency interval. The leaves can be exposed by the normalization
  in the next section. One probe cannot expose two different leaves.
* For $H+1\le N\le rH$ the root can beat $B$ with any one $A_i$
  and with no two. This is exactly $J_k$.
* More generally if $Hu_j<N\le Hu_{j+1}$ with $0\le j<k-1$,
  it can beat $B$ with a nonempty indexed subset of $A$ precisely
  when the difference of its largest and smallest indices is at most
  $j$. In particular the restriction to indices $1,1+(j+1),\ldots$
  up to $k$ gives another copy of the middle geometry on
  $\lceil k/(j+1)\rceil$ indexed leaves, plus $B,z$.
* At exactly $Hu_{k-1}+1$ all labels can win uniquely and the
  closure becomes the identity forever. Its permanent cost is two
  by the [identity construction](PROBES.md#4-what-happens-at-one-copy).

The notation $J_k$ distinguishes this geometry from the pair-rule example of [the four-probe construction](PLATEAU.md). A small common positive rational shift of every leaf's score relative to the root on each probe makes every failed root comparison strict. Choose it small enough to retain every designated first win and every leaf exposure, a finite list by (7). This cannot create any new root win, so the history from $H$ is unchanged. Clear denominators again if desired.

The ratio $rH/(H+1)$ can be made arbitrarily large. The plateau need
not start at the first budget where anti-exchange holds. This result
makes no claim of two-premise rules during that interval.

## 5. Why two probes cannot do this with one possible dependent label

Suppose a finite prefix of a real **two-probe** experiment has a root
$z$ and every other label can win against all opponents. Its entire
prefix closure then has a permanent realization by at most two probes.

To prove it, subtract the root scores. The finitely many available
frequencies in $[0,1]$ include both endpoints. For each leaf the root
beats it on an initial segment, a final segment, or the empty set of
these frequencies. A full set is impossible since each leaf can win.
For each nonempty initial segment choose a cutoff inside the gap just
after it. For a final segment choose one in the gap just before it.
In each gap put all initial cutoffs strictly before all final cutoffs,
with all cutoffs distinct. The resulting relatively open initial and
final intervals have a common point for a family exactly when its
discrete segments had a common point. Indeed two opposite segments
that missed each other still miss, and otherwise the extremal segments
give a common discrete frequency.

Use affine leaf scores $x-\theta$ or $\theta-x$ for these intervals,
with root score zero. An empty segment uses a strictly positive affine
score. Choose those positive profiles on distinct rays. All leaf
profiles $v$ now have a positive coordinate, and no two are positive
multiples. For each choose two independent positive frequencies $w$
with $w\cdot v>0$, and collect all these choices in $W$. Rescale each
profile to

$$
 u_v=v/\left(\sum_{w\in W}(w\cdot v)_+^2\right)^{1/2}.
$$

Then $\sum_{w\in W}(w\cdot u_v)_+w$ evaluates to one on $u_v$ and
strictly less on every other profile by Cauchy–Schwarz. Equality would
force all positive parts identical and the two independent frequencies
chosen for $v$ would force equality of profiles. Thus each leaf wins
uniquely, with a rational approximation of the exposing direction
sufficing. Positive rescaling preserves all root comparisons.

Consequently **three is the least number of probes** for an unbounded
temporary permanent cost when only one label can be dependent.
