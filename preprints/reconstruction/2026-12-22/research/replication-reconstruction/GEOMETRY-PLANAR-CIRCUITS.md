# How many alternatives can a planar flag need?

**Graviterra** · Independent composition

[Planar tensor tests](DEEP-TWO-SCORES.md#8-exactly-which-tests-suffice-for-arbitrary-flags-in-a-plane) · [Convex geometries](THEOREM.md) · [Rooted circuits](CHANNELS.md#2-the-constraint-from-a-minimal-dependency)

A large circuit forces many distinct top lines in every realization.
For planar flags over $\mathbb F_q$, the largest possible size of a minimal set
generating a new label is **exactly $q+1$**. Over an infinite field these
sizes are unbounded. This holds even for geometries with every singleton
closed and just one nontrivial rooted circuit.

In contrast, pair implications obey a strong restriction over every field.
At a fixed root, three disjoint generating pairs always have a further
generating pair among their endpoints if singletons are closed. We use
the structure behind this obstruction to prove that recognizing the
**entire closure** of a supplied two-premise geometry by arbitrary planar
flags is $\exists\mathbb R$-complete. In particular we must exclude
unrequested higher-order dependencies.

These are written proofs, using the degree-preserving planar test
reduction in [Theorem 8](DEEP-TWO-SCORES.md#8-exactly-which-tests-suffice-for-arbitrary-flags-in-a-plane).

## 1. Normalized scores

Fix a field $K$ and a two-dimensional vector space over it. A flag $i$
has finite real weights $a_i\ge b_i$, gap $d_i=a_i-b_i$, and a top line
$L_i$. When $d_i=0$ choose any line. Use sums of total-weight tensor
cuts at every degree. A label $G$ belongs to the closure of $S$ when
adjoining $G$ changes none of these sums.

Take a finite palette $\mathcal L$ consisting of all assigned lines in a
comparison and one unused line if available, adding further actual lines
if necessary to have at least three. Write $k=|\mathcal L|$. The normalized
score vector of $i$ has coordinates

$$
 s_{i,J}=a_i-d_i\mathbf 1_{L_i=J}\quad(J\in\mathcal L),
 \qquad s_{i,*}=a_i-d_i/2.
 \tag{1}
$$

The last test is the determinant, whose cost is two. By the planar test
reduction a label belongs to the closure of a nonempty family exactly
when its vector is dominated coordinatewise by a convex combination of
the family's vectors. Indeed, strict separation from the downward convex
hull gives a nonnegative normal. Normalize it to a probability vector,
approximate by rationals and clear the denominators and costs to get an
actual product of tests. The converse follows by taking scalar products.
The empty set is closed.

A rooted circuit $(B,G)$ means $G\notin B$ and $B$ is inclusion-minimal
among sets generating $G$. We count **premises**, so its size here is
$|B|$.

## 2. The sharp number of premises

**Theorem A.** Suppose $(B,G)$ is a rooted circuit with $r=|B|\ge3$.
Then $G$ has a positive gap and at least $r-1$ distinct top lines other
than $L_G$ occur among positive-gap members of $B$. In particular
$r\le k$. No singleton hypothesis is needed.

*Proof.* Write $a=a_G$, $d=d_G$, $C=L_G$. For probabilities $p_i$ on $B$
put

$$
 A=\sum_{i\in B}p_i a_i,\qquad
 D_J=\sum_{i\in B:L_i=J}p_i d_i.
$$

Maximize the common slack $z$ of the convex domination in (1). With
$u=A-a-z$ the constraints become

$$
 D_J\le u\quad (J\ne C),\qquad D_C\le u+d,\qquad
 \sum_JD_J\le 2u+d.
 \tag{2}
$$

The optimum is nonnegative and attained, since for fixed $p$ the best
$z$ is a continuous minimum of finitely many score differences on a
compact simplex. Choose a vertex of the optimal face, which is also a
vertex of the feasible polyhedron. All $p_i$ are positive by minimality.
There are $r+1$ variables $(p,z)$ and one probability equality, so at
least $r$ inequalities in (2) are tight. Otherwise a nonzero direction
preserving the equality and all tight rows allows small changes in both
directions, contradicting extremality.

We will use the following elementary observation. If the candidate and
premises together have at most two positive-gap top lines, a shared
basis splits them. Only the two basis scores matter, since each tensor
word has a score additive in those two letters. A candidate beating
all opponents requires a fraction in $[0,1]$ satisfying one strict
affine inequality per opponent. If the intersection is empty, at most
two opponents suffice, by taking the strongest lower and upper bounds
or a single impossible inequality. A nonempty intersection contains
a rational fraction. Thus $r\ge3$ excludes such a shared basis.

In (2), $u\ge0$. If $u=0$ every positive-gap premise is on $C$, which
we just excluded. Hence $u>0$. Let $t$ count tight rows indexed by
$J\ne C$. Each of these lines carries positive gap. If the $C$ row is
tight, the sum bound forces $t\le1$. For $t=0$ there are at most two
tight rows. For $t=1$ the two line loads already exhaust $2u+d$ and all
positive gaps are on those two lines. Both cases are impossible.
Therefore $r\le t+1$, proving the line count. If $d=0$, then
$t\ge2$ exhausts the sum bound with exactly two lines. The equal-weight
candidate splits in their basis, again impossible. ∎

**Sharpness.** Choose any $k\ge3$ distinct lines, one of them $C$. Put
one premise $F_J$ on each line with gap one, and a candidate $G$ on
$C$, using

$$
 a_{F_C}=\frac1{k^2},\qquad
 a_{F_J}=\frac{k+1}{k^2}\ (J\ne C),\qquad
 a_G=0,\quad d_G=1-\frac2k.
 \tag{3}
$$

The uniform mixture of the premises has $A=1/k$ and dominates $G$.
For any dominating mixture, the determinant requires $A\ge1/k$.
Writing $p_C$ for the mass on $F_C$, we have

$$
 A=\frac{k+1}{k^2}-\frac{p_C}{k},\qquad
 p_J\le A\quad(J\ne C).
$$

Thus $p_C\le1/k$, while $1-p_C\le(k-1)A$ gives $p_C\ge1/k$.
All inequalities must be equalities, so the uniform mixture is unique.
Unused kernels impose only $0\le A$.

Every premise $F_J$ beats all other labels on the uniform mixture of
linear tests killing the other $k-1$ chosen lines. It scores $a_{F_J}>0$,
the candidate scores at most zero, and every other premise loses
$1/(k-1)>1/k$, greater than the maximum difference of their top weights.
Hence (3) gives exactly one rooted circuit. Over $\mathbb F_q$ there
are $(q^2-1)/(q-1)=q+1$ lines, proving the sharp bound. The same example
works on any selected $k$ lines over any larger field.

**Field comparison.** The classes of finite closures realizable over
finite fields form a strictly increasing chain in the field size, and
their union is the common class over every infinite field. Indeed an
unused linear kernel contributes just $a_i$ for every label. Its
domination constraint $a_G\le A$ follows from any line constraint at
$J\ne C$, since $D_J\ge0$. Thus adding or dropping unused kernels
preserves the closure as long as we retain at least two kernels in all.
Transfer the finitely many assigned lines injectively to any field
with room for them. The example (3) makes each inclusion strict by
Theorem A. Such a transfer even preserves comparisons at each degree.
In any winning word for $G$ replace every unused kernel by a retained
one different from $C$. Its cost and score at $G$ are unchanged and
all rival scores can only decrease.

## 3. The graph of generating pairs

Assume from here on that all singletons are closed. For a fixed root
$G$, make a graph on the other labels, joining $i,j$ when
$G\in\operatorname{cl}(\{i,j\})$. This graph is defined even if there
are also higher-order circuits. We derive a formula for every edge.

For a probability vector of normalized test weights $(w_J,w_*)$, put

$$
 x_J=w_J+w_*/2,\qquad x=x_C.
$$

The score of flag $i$ is $a_i-d_ix_{L_i}$. For distinct lines $J,H$
we have $x_J+x_H\le1$. Any nonnegative pair summing to one can be
attained by using just the two linear tests.

Assign equal-weight rivals to $C$. Separate rivals into three groups.

* A rival on $C$ requires either $x>\ell_i$ (group $P$) or $x<u_i$
  (group $Q$) for the root to beat it. Indeed $a-dx-(a_i-d_i x)$
  has opposite strict signs at $0$ and $1$, since neither singleton
  generates the other. Each threshold is in $(0,1)$.
* Every remaining rival $i$ is in group $R$, on a line other than $C$,
  with $d_i>0$. At fixed $x$ the best possible comparison for $G$
  uses $x_{L_i}=1-x$. Thus a strict win against this one rival is
  possible exactly for

$$
 x<u_i=\frac{a-b_i}{d+d_i}.
$$

  Here $b_i<a$ and $a_i>b_G$ since otherwise one singleton would
  generate the other. Thus $0<u_i<1$. Also put
  $v_i=(a_i-a)/d_i<1$.

**Theorem B.** The entire edge set consists of the following pairs.

1. $i\in P$, $j\in Q\cup R$ with $\ell_i\ge u_j$.
2. $i,j\in R$ with $L_i\ne L_j$ and $v_i+v_j\ge1$.

*Proof.* Pairs involving $P$ or $Q$ are decided by intersection of
the permitted intervals in $x$, since any lone $R$ rival can be tested
optimally at the selected $x$. Two $R$ rivals on the same line are
beaten together by killing that line. For two on different lines a
strict win requires

$$
 x_{L_i}>v_i+(d/d_i)x,\qquad x_{L_j}>v_j+(d/d_j)x.
$$

This implies $v_i+v_j<1$. Conversely if this holds, since both $v$'s are
less than one there are positive numbers summing to one strictly greater
than the respective $v$'s. Use those two linear tests, giving $x=0$.
In each case real strict wins yield actual words by approximation. ∎

**Two consequences.**

* There is no induced matching of size three. Two disjoint edges
  of type 1 have a cross edge by taking the larger lower threshold.
  For two disjoint edges of type 2, take an endpoint of largest $v$.
  At least one endpoint of the other edge has a different line, and
  its $v$ plus the chosen maximum is at least one. Thus there is again
  a cross edge.
* Every induced subgraph on $m$ vertices has at most $(m+1)^2$
  maximal independent sets. For such a set record a member of largest
  $\ell$ in $P$ and a member of largest $v$ in $R$, using a null marker
  in either missing group. These two choices determine the set.
  Indeed include every $P$ member up to the recorded lower threshold,
  and all $Q$ members whose upper threshold exceeds it. Use zero as the
  lower threshold if there is no $P$ member. If $R$ has a recorded
  member $j$, include every $R$ member $i$ with $u_i$ above that lower
  threshold, $v_i\le v_j$, and either $L_i=L_j$ or $v_i+v_j<1$.
  Every such $i$ is compatible with the entire set. For a member on a
  different line from $j$ this follows from $v_i+v_j<1$ and maximality
  of $v_j$. For one on the same line, use $v_i\le v_j$ and compatibility
  of all the other lines with $j$. Hence maximality forces inclusion.

In particular, a seven-label convex geometry in which three disjoint
pairs of leaves each generate the center and there are no other rooted
circuits is impossible for planar flags over any field. The stated
operation is a closure, and anti-exchange holds because only the center
can enter as a new consequence.

## 4. Recognition of a complete two-premise closure

**Theorem C.** Fix any field. Given a finite convex geometry by all pair
closures, with every singleton closed and every nontrivial membership
witnessed by a pair, deciding whether its **full closure** is realized
by planar flags over that field is $\exists\mathbb R$-complete.

**Upper bound.** For each root $G$ compute its prescribed graph of
generating pairs. Enumerate every maximal independent set. We may
reject as soon as the prefix induced by the first $m$ vertices, in
any order, has more than $(m+1)^2$ such sets, by Theorem B.

This is a polynomial-time enumeration with that stopping rule. Start
with the empty set. When inserting a new vertex $v$, for every old
maximal independent set $I$ consider

$$
 I,\qquad (I\setminus N(v))\cup\{v\}.
$$

Remove duplicates and discard nonmaximal sets. Every new maximal set
omitting $v$ was already maximal. For one containing $v$, extend its
other vertices to an old maximal set $I$. The second expression contains
the desired set and must therefore equal it.

Require generation for every prescribed edge and strict separation
from each nonempty maximal independent set at its root. These are all
the required comparisons. A set omitting $G$ generates it in the
prescription exactly if it contains an edge. Every other set is
contained in a maximal independent set, so the strict comparisons
exclude every additional dependency, even a large circuit as in (3).

For $n$ labels use up to $n+1$ line colors, limited to the actual number
of lines if fewer. If the palette has fewer than three colors, add
actual lines to reach three. Use one zero-one indicator per label and
color with row sum one. Formula (1) now gives polynomial expressions in
the indicators and the real weights. Require $a_i\ge b_i$. Generation
is witnessed by probabilities on the edge dominating the root.
Separation is witnessed by a probability vector of test weights whose
scalar product with the root strictly exceeds those with the prescribed
opponents. The resulting existential real formula has polynomial size.
Every coloring can be realized over the fixed field.

**Hardness.** Use the
[uniform planar order-type problem, CG1](https://arxiv.org/pdf/2407.18006#page=51)
and the [order construction and sign reduction](DEEP-TWO-SCORES.md#2-recognition-via-planar-order-types).
Use at least three original labels. The construction finds an order
$0,1,\ldots,m$ in which $\chi(0,i,j)=+$ for $0<i<j$, sending failure
to the seven-label negative instance above. Whenever the source is
realizable, there is a realization in this order with first coordinate
strictly increasing and second strictly decreasing.

Replace each label by consecutive copies $i^-,i^+$, and add outside
anchors $L,R$ at the left and right ends. The following rules specify
**all** increasing triple signs in polynomial time.

* Any triple containing either outside anchor has sign $+$.
* For three distinct original labels use their original sign.
* For an interior triple containing both copies of one label use $+$
  when they are the first two, and $-$ when they are the last two.

For each increasing triple, prescribe generation of the middle by its
endpoints precisely for sign $+$. Only these pair implications apply,
directly to the pairs of the input set. Test validity of this operation
as a convex geometry, sending failure to the same negative instance.
An idempotence defect uses at most four original premises, since each
intermediate premise needs at most two. An anti-exchange defect uses at
most two original premises, since each crossing implication uses the
newly adjoined label and at most one original premise. In the latter
test the base can be replaced by its closure after idempotence has
been verified. These tests take polynomial time.

For realizable source data, choose $M$ larger than every positive
chord slope $(y_i-y_j)/(x_j-x_i)$ for $i<j$. Replace $(x_i,y_i)$ by
$(x_i-\epsilon,y_i+M\epsilon)$ and $(x_i+\epsilon,y_i-M\epsilon)$.
For sufficiently small positive $\epsilon$ the within-copy slopes are
$M$, all other slopes are smaller, and all old strict triple signs
persist. Choose $R$ just below and far to the right so all slopes to it
are smaller than all interior slopes. Choose $L$ to the left and high
enough for all remaining positive signs. This realizes every specified
sign. By the two-score interval rule it realizes the entire prescribed
closure in a shared basis.

Conversely, consider any planar flag realization. For every ordered
interior pair $i<j$ the positive anchor triples imply
$i\in\operatorname{cl}(\{L,j\})$ and
$j\in\operatorname{cl}(\{i,R\})$. By
[Lemma 6](DEEP-TWO-SCORES.md#7-allowing-arbitrary-orientations-of-flags-in-a-plane),
if $a_i\ge a_j$ then $i$ shares a distinguished line with $L$,
and if $a_j\ge a_i$ then $j$ shares one with $R$. At most one interior
label lacks either match. Select one copy per original label avoiding
that exception. They split in a common basis and inherit precisely the
required original pair verdicts. The comparisons involving original
label $0$ force the intended order up to reversal. Swap basis scores
if necessary. A small addition of $\epsilon x_i^2$ to each second
coordinate makes all zero increasing determinants positive and
preserves every strict sign and order. The selected points now realize
the original uniform table. ∎

The pair hypothesis belongs to the **input** of Theorem C. The flags
in a proposed realization are allowed arbitrary orientations, and the
upper bound verifies that all their higher-order memberships agree
with that input. Theorem A shows why checking only their pair table
would leave a gap.
