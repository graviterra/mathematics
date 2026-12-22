# Which avoidance complexes can occur at successive budgets?

**Graviterra** · Independent composition

[One possible dependent point](ONE-ROOT.md) · [Probe counts](PROBES.md) · [Three-probe histories](PLATEAU-THREE.md) · [Longer prohibitions](HISTORIES-LONGER.md) · [Sharp exponential base at three](HISTORIES-ENERGY.md)

Fix a root $z$ and a finite nonempty set $X$ of leaves. Require each
leaf to win uniquely against every other label on some single probe.
Only $z$ can then be added as a new consequence at any budget. Let
$\Delta_N$ contain the sets of leaves that $z$ can beat simultaneously
using at most $N$ slots. These are the avoidance complexes at $z$.
We allow any finite number of additive probes, with repetitions.

Two results describe the possible histories.

* **A finite criterion for the entire history.** Each requested first
  win has a separate test involving only its own slots. Every collection
  of shorter words using those slots equally often must collectively
  cover the target. A consistent choice of covers is also sufficient.
* **An exact speed limit from the first two budgets.** Suppose the
  root can beat each leaf individually in one slot and no two together.
  Join two leaves by an edge if it still cannot beat them together in
  two slots. The earliest possible win against any set equals the
  minimum number of directed paths in an acyclic orientation of its
  induced graph, counting the one-vertex paths. One design attains
  these earliest times for every set at once.

For example, if every pair still fails at budget two, beating $m$
leaves together takes at least $2^m-1$ slots. This is sharp even with
just $2m$ probes. Nesting and the separate conditions from splitting
words permit a time as small as $2m-1$.

All arguments below are written proofs. The number of primitive probes
is unrestricted in the characterization. The constructions can use
nonnegative integer scores.

## 1. A local test with balanced collections

Prescribe nested simplicial complexes $\Delta_N$ on $X$ containing
$\varnothing$, for $N\ge1$. The prescription can be recorded by the
first times

$$
 d(A)=\min\{N\ge1:A\in\Delta_N\},
$$

with value $\infty$ if the set never appears. If a final complex is
specified it must be the union of the finite stages. Put
$H=\max\{d(A):d(A)<\infty\}$, which is finite on this catalogue.

For **each** nonempty $A$ with finite $n=d(A)$ make an independent
choice as follows. Give the slots of a requested winning word the
names $1,\ldots,n$. For every vector

$$
 r\in\mathbb Z_{\ge0}^n,\qquad 1\le |r|=\sum_jr_j<n,
$$

choose a face $F_A(r)\subseteq A$ in $\Delta_{|r|}$. The vector $r$
can repeat slots and omit others. A nonempty collection of these
vectors, with repetitions permitted, is **balanced** if its sum is
$b\mathbf1$ for some positive integer $b$.

**Theorem 1.** The prescribed history is realizable if and only if the
choices can be made so that for every $A$ and every balanced collection
$\mathcal B$ on its $n$ slots,

$$
 \boxed{\displaystyle\bigcup_{r\in\mathcal B}F_A(r)=A.}
 \tag{1}
$$

For $n=1$ there are no shorter words and the condition is empty.
The test is finite. Equivalently, for each $i\in A$ require

$$
 \mathbf1\notin
 \operatorname{cone}\{r:i\notin F_A(r)\}.
 \tag{2}
$$

Here the cone uses nonnegative real combinations. If it contained
$\mathbf1$, take a representation with minimal support. The supporting
vectors are linearly independent, since a dependence could remove
a coefficient. The coefficients are therefore rational by linear
algebra. Clearing denominators gives a violating balanced collection
using at most $n$ distinct vectors. Conversely such a collection gives
cone membership. Thus only finitely many choices and linear systems
need be considered.

*Necessity.* Use gains equal to the score of $z$ minus the score of
the leaf. Fix an actual shortest word for $A$. Take $F_A(r)$ to be
the leaves in $A$ with strictly positive gains when its slots are
repeated according to $r$. Over a balanced collection every leaf in
$A$ has total gain $b$ times its strictly positive gain on the chosen
word. Some shorter word in that collection must beat it.

*Sufficiency, one target.* For each $i\in A$, separate $\mathbf1$
from the finitely generated closed cone in (2). This gives a row
$g_i\in\mathbb R^n$ with

$$
 g_i\cdot\mathbf1>0,\qquad
 g_i\cdot r\le0\quad(i\notin F_A(r)).
 \tag{3}
$$

Use the $n$ columns as local probes. The word using each once beats
all of $A$. Whenever a shorter word wins against a subset, that subset
lies in the prescribed face $F_A(r)$. Any longer word using these
probes is free to win against any subset of $A$.

*Combining all targets.* There are two distinct issues. The
construction must preserve every short delay and must exclude all
forbidden sets forever.

First subtract a small positive constant from every entry of the
local rows in (3). Keep each designated win and make every displayed
nonpositive inequality strict. There are finitely many, so rational
entries suffice. Multiply the entire local matrix by a common positive
factor so that no gain exceeds one. Complete the probes to all of $X$
by putting gain $-|X|$ on every leaf outside $A$.

For each local matrix, if a word has length $l\le H$ and
$S\notin\Delta_l$, at least one leaf in $S$ has **strictly negative**
gain on that word.
Indeed this holds outside $A$ by construction. Inside $A$ the
disallowed case must have length below $d(A)$, and (3) applies.
Take a positive rational $\epsilon$ small enough that a negative
gain witnessing each such failure is at most $-\epsilon$ in every
local matrix. If there are no failures use $\epsilon=1$.

Order the local matrices arbitrarily and multiply matrix number $j$
by $M^j$ for an integer $M>1+H/\epsilon$. For a mixed word of length
$l\le H$, let $j$ be the highest index it uses, and let $h$ be its
number of letters there. If $S\notin\Delta_l$, then $S\notin\Delta_h$.
The highest part has gain at most $-\epsilon M^j$ on some member of
$S$. All lower parts together contribute at most $HM^{j-1}$ there,
so the mixed word fails. Every designated win still works within its
own matrix.

Finally, if $S$ never appears, it lies in no designated $A$. Each
individual probe, before its matrix scaling, has total gain on $S$
at most $(|S|-1)-|X|<0$. This remains negative after scaling and
addition of any number of probes. Thus no word ever beats $S$.

Set the root scores to zero and the leaf scores to minus their gains.
For each leaf add one private probe giving it score one and every
other label score zero. This exposes all the leaves in one slot.
Private probes give no positive gain to the root on any leaf, so
deleting them from a winning word against a nonempty set only helps.
Clearing denominators and translating each probe by a common integer
gives nonnegative integer scores. The probe count is at most

$$
 |X|+\sum_{\varnothing\ne A,\ d(A)<\infty}d(A).
$$

This also handles a history in which no nonempty face ever appears.
Every prefix is a convex geometry since only the root can be added.
This proves the theorem. ∎

**Consequences.** The argument applies to the avoidance history at
any one root of an arbitrary finite real score experiment. Exposing
the leaves is free for this purpose. It does not claim simultaneous
control of several roots. The attainable one-root histories are
closed under pointwise unions. For each face take the choices in
Theorem 1 from any history attaining its earliest time in the union.
All the shorter faces used there are allowed in the union.

The ordinary split condition

$$
 \Delta_{i+j}\subseteq
 \{S\cup T:S\in\Delta_i,\ T\in\Delta_j\}
$$

comes from partitioning a word in two. It can choose different,
incompatible covers for different partitions. Theorem 1 uses a single
assignment of faces for all shorter words on each witness.

## 2. A sharp formula when the first two budgets are prescribed

Assume $\Delta_1$ consists of the empty set and every singleton, and prescribe $\Delta_2\supseteq\Delta_1$ with no faces of size three or more.
Form a graph $G$ on $X$ with $ij$ an edge exactly when
$\{i,j\}\notin\Delta_2$. No triple can occur at budget two by the split
condition. For $S\subseteq X$ define

$$
 P_G(S)=\min_D\#\{\text{nonempty directed paths of }D\},
 \tag{4}
$$

where $D$ ranges over acyclic orientations of $G[S]$. Count paths
of all lengths, including every singleton, and let $P_G(\varnothing)=0$.

**Theorem 2.** For every experiment with the prescribed first two
budgets,

$$
 \boxed{d(S)\ge P_G(S)\quad(\varnothing\ne S\subseteq X).}
 \tag{5}
$$

There exists one experiment with those budgets attaining equality on
all nonempty sets. In particular the largest possible history under
these two initial constraints has
$\Delta_N=\{S:P_G(S)\le N\}$.

*Lower bound.* Suppose a word of $n$ slots beats $S$. Write $g_{ip}$
for its gain against leaf $i$ in slot $p$. For each $i\in S$ there
is a positive threshold $t_i$ for which the two sets of slots

$$
 W_i=\{p:g_{ip}\ge t_i\},\qquad
 E_i=\{p:g_{ip}\le-t_i\}
$$

satisfy $|W_i|>|E_i|$. Indeed integrate the difference of the two
counts over positive thresholds. The result is $\sum_p g_{ip}>0$.
Set $x_i=|W_i|\ge1$. The $W_i$ are disjoint because a single probe
never beats two leaves.

For an edge $ij$, either $W_i\subseteq E_j$ or $W_j\subseteq E_i$.
Otherwise take $p\in W_i\setminus E_j$ and $q\in W_j\setminus E_i$.
Together these slots strictly beat both leaves, contrary to the edge.
Orient $i\to j$ when $W_i\subseteq E_j$. This implies
$x_i\le|E_j|<x_j$, so the orientation is unique and acyclic.
Disjointness gives

$$
 x_j\ge1+\sum_{i\to j}x_i.
 \tag{6}
$$

The number of directed paths ending at $j$ obeys equality in this
recursion. Induction in increasing order of the $x_j$ shows that
$x_j$ bounds that number from above. Summing and using
$n\ge\sum_{j\in S}x_j$ proves (5).

*Earlier use of the recurrence.* [Wigderson and Yehudayoff, p. 35](https://www.math.ias.edu/~avi/PUBLICATIONS/WigdersonYe_ML2016.pdf#page=7) count paths from a vertex to control error propagation in population recovery. Reversing the edges gives the same local path count as in (6). Their bound takes the maximum over vertices. The new issue in (5) is why the observed failures at budget two force a lower bound by the sum, and why minimizing that sum on each induced graph gives simultaneous sharpness.

*Attainment for an orientation.* Fix an acyclic orientation $D$ on all
of $G$. Use one probe for each vertex $i$. It gives root gain $1$ on
$i$, gain $-1$ on each out-neighbor, and zero elsewhere. For a count
vector $c$, beating $j$ requires

$$
 c_j\ge1+\sum_{i\to j}c_i .
$$

To beat $S$, counts outside $S$ can be set to zero. The coordinatewise
minimum within $S$ follows by equality in the recursion on $D[S]$.
Its total is precisely the number of directed paths in $D[S]$.
Private probes expose the leaves without accelerating any root win.
Every such orientation therefore gives exactly the specified first
two budgets.

*Simultaneous attainment.* Any acyclic orientation of an induced
subgraph extends to all of $G$ by extending a topological order.
Taking the pointwise union of the orientation histories gives the
minimum in (4) for every subset at once. The union consequence of
Theorem 1 supplies one experiment for that history. ∎

**Finite check.** For each of the 64 labelled graphs on four vertices
and each of the 24 total orders, I oriented edges forward and enumerated
the nonnegative count vectors on the four vertex probes through length
15. For every nonempty target the first win agreed with direct recursive
enumeration of directed paths in the induced orientation. All 23,040
comparisons passed. This checks the orientation construction in that
size. The lower bound for arbitrary scores uses (6).

Every nonempty clique contributes one path in every acyclic orientation.
If $G$ admits a transitive orientation then every path in it is a
clique, so $P_G(S)$ is exactly the number of nonempty cliques of
$G[S]$. Conversely equality for $S=X$ requires a transitive
orientation. A directed path $i\to j\to k$ without the edge
$i\to k$ would give an extra path, since acyclicity excludes $k\to i$.

## 3. An exponential obstruction invisible to splitting

If $\Delta_2$ has no pairs, $G$ is complete. Thus for every nonempty
set $S$ with $m$ leaves,

$$
 \boxed{d(S)\ge 2^m-1.}
$$

Any total order in the construction of Theorem 2 attains this
simultaneously for all $S$, using one probe and one private probe
per leaf. Within a chosen $S$ the least counts in order are
$1,2,4,\ldots,2^{m-1}$. This also proves the bound for an arbitrary
experiment restricted to any $m$ leaves no two of which can be beaten
together in two slots, whenever a joint win is possible.

By contrast the proposed history

$$
 \Delta_N=\{S:|S|\le\lceil N/2\rceil\}
$$

is nested and satisfies every split condition because the ceiling is
subadditive here. On three leaves it requests all pairs first at three
and the triple first at five. The triple actually needs at least seven.
For $m$ leaves the request is $2m-1$, versus $2^m-1$.

There is also a direct obstruction at larger initial budgets. Suppose
no two of $m$ chosen leaves can be beaten together through $2q$
copies. Regard all words of lengths one through $q$ as new primitive
probes. No two of the new probes can beat a pair. A successful old
word of length $n$ splits into $\lceil n/q\rceil$ such probes.
Consequently

$$
 n\ge q(2^m-2)+1 .
$$

This last estimate is a lower bound. The sharp formula (4) concerns
the first two budgets.

## 4. Prescribing only upper bounds on what may be visible

Suppose nested complexes $\Gamma_N$ specify which wins are permitted,
without requiring them to occur. There is a **largest realizable
history** $\Delta_N\subseteq\Gamma_N$. For a nonempty $A\in\Gamma_n$,
try every $l\le n$ with $A\in\Gamma_l$. Use the local test of
Section 1 with $l$ slots and shorter choices
$F_A(r)\in\Gamma_{|r|}$. Include $A$ at budget $n$ precisely if at
least one such test succeeds.

At length $l$, the local
construction alone gives an experiment within the envelope that wins
against $A$ by $l$. No word can beat even one leaf outside $A$, and
after $l$ every subset of $A$ is allowed. Conversely every actual
first win passes the corresponding local test. Take the union of one
history for each earliest attainable win.

This search has a finite horizon. Suppose $\Gamma_N$ is constant
from $h$ onward, and put $q=\max(1,h-1)$. A nonempty final face $A$
of size $m$ can appear in some permitted history exactly if each of
its singletons is allowed at budget one. Necessity follows by taking
one winning letter for each leaf. For sufficiency order $A$ and use
one probe per leaf, with gain one on itself, $-(q-1)$ on all later
leaves, zero on earlier leaves and $-|X|$ outside $A$. Expose all
leaves with private probes. The recursion for minimal counts is
$c_j=1+(q-1)\sum_{i<j}c_i$ on any ordered target within $A$.
No pair can be beaten before $q+1\ge h$, so this design is permitted.
It beats $A$ in

$$
 1+q+\cdots+q^{m-1}
$$

slots. This bounds the first time that needs to be sought for each
eligible target.

**Only some budgets specified.** Given nested prescriptions for selected budgets and for the terminal complex, use the next specified complex as the upper bound at every earlier unspecified budget. After the last finite checkpoint use the terminal complex. The desired experiment exists precisely when the largest history under these bounds reaches every checkpoint and its union is the required terminal complex. Necessity follows because every admissible history is below the largest one. Sufficiency uses its simultaneous realization. This specializes the [general decision procedure](TRANSITIONS.md#4-a-finite-test-for-arbitrary-prescribed-checkpoints) to one possible dependent label.
