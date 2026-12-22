# A positive weighted path remembers every report

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Rigidity theorem for two full geometries.** Suppose the unit indicator
pairings of one geometry, just on uniform reports on binary cubes, can
be reproduced in another by assigning **arbitrary positive weighted
paths** to those reports. Then the geometries agree on every unit
indicator pairing, including every rational joint law on mixed
alphabets. This permits auxiliary coordinates, any number of layers,
different weights on every report and different assignments for each
finite cube. The assignments need only reproduce the numbers. They
need not preserve addition, refinement, permutations or a matrix rank.

The main step recovers a path from its test pairings. For each positive
time away from a jump, its partition is the unique maximizer of a
variational problem over all ordinary reports. This also gives
injectivity for **signed** paths on a common support by lifting both.
The comparison of the two geometries below uses positivity.

This is a written proof. The hypothesis that one geometry can realize
these numbers by paths in the other is additional. I do not know how
to deduce it for arbitrary objects.

## 1. Setup and statement

Use the unrestricted coordinate universe and (O1)–(O7) of
[Definition 4.1](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11).
Use bit units throughout. Use the rank interpolation identities and
metric properties of [the strictness proof](strictness.md) and
[the two-flag interpolation argument](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-independence/REDUCTION.md).
Write $[A,B]$ for the pairing of flags, $A\boxplus B$ for twice their
metric midpoint, and a report or path for its image when taking
pairings. We use

$$
 \|A\boxplus B\|^2=\|A\|^2+\|B\|^2+2[A,B],
 \qquad [Q,A\boxplus B]\ge [Q,A]+[Q,B].
$$

Addition is 1-Lipschitz in either variable by the midpoint inequality.
For ordinary positive unit indicators the [information bounds](information.md)
give

$$
 \tfrac12 I(P;Q)\le [P,Q]\le I(P;Q).
 \tag{1}
$$

Paths on one chain add by adding their quantile functions, whenever
the indicated sum is a quantile on that chain. This follows from
(O2) and uniqueness of metric interpolation. Pairings of any two
paths on a common support multiply by $m$ under unnormalized
simultaneous replication on $m$ copies. Indeed (O7) with two equal
scalar columns preserves the rank of the sum of any two cuts after
normalization. Modularity gives their intersection ranks, and (O4)
removes the normalization. We use no separate disjoint matrix
independence axiom.

A positive path means a weighted chain whose jump times are all
nonnegative, allowing zero times and the zero path. Write $P_s$ for
its ordinary report at time $s>0$, and $T$ for the full report of
the chosen support. Such a path $W$ has a chain of reports

$$
 P_0^*=\text{constant},\quad P_1^*,\ldots,P_r^*=T
$$

in increasing order of refinement. The increment from $P_{i-1}^*$ to
$P_i^*$ has weight $\alpha_i$, with
$\alpha_1>\cdots>\alpha_r\ge0$. Omit redundant levels. Thus $P_s$
is the last level with $\alpha_i\ge s$, or constant if there is none.
The flag of $W$ is the sum along this chain of the indicators weighted
by $\alpha_i-\alpha_{i+1}$, with $\alpha_{r+1}=0$.

Let the two geometries have pairings $[\, ,\, ]_1,[\, ,\, ]_2$. The
comparison hypothesis is that for every finite binary cube there
are positive paths $W_P$ of the first geometry, one for each uniform
report $P$ of the cube, such that simultaneously

$$
 [W_P,W_Q]_1=[P,Q]_2. \tag{2}
$$

Uniform means that the cells have equal size. In fact it suffices
to require (2) for arbitrarily large cube dimensions.

## 2. Increasing the weights of a chain

Here and through §3 work in a single geometry. Suppose $W,\widehat W$
use the same chain with respective weights $\alpha_i,\widehat\alpha_i$
and $0\le\alpha_i\le\widehat\alpha_i$. The two lists are decreasing,
with ties allowed. For every ordinary report $Q$,

$$
 [Q,\widehat W]\ge [Q,W]. \tag{3}
$$

More precisely, if at some index $i$ we have
$P_i^*=(P_{i-1}^*,D)$ for a report $D$ independent of $P_{i-1}^*$,
then

$$
 [Q,\widehat W]-[Q,W]\ge
 (\widehat\alpha_i-\alpha_i)[Q,D]. \tag{4}
$$

Here $D$ need not be uniform. We give the approximation argument
because the difference of the weight lists need not be decreasing.

Take $m$ independent copies. For every layer make a uniform binary
label $L_j$ of rate $H(P_j^*\mid P_{j-1}^*)$ up to $o(1)$, nearly
determined by $(P_j^*)^m$ and exactly independent of all preceding
labels. At the specified layer it should also be nearly determined
by $D^m$. Here nearly determined means conditional entropy $o(m)$.
To see these choices simultaneously, first use the
[random binning lemma](information.md#3-a-counting-lemma) on the
uncorrected inputs, with side information $(P_{j-1}^*)^m$ and with
source $D^m$ at the specified layer. Take one label value at zero
rate. Every earlier uncorrected label is a function of the current
side information. Hence by induction and the triangle inequality for
total variation the joint labels are $o(1)$ from independent uniform
labels. Append a fresh block of the full label size and rebalance
the joint cells by changing $o(1)$ of the labels, as in
[the exact correction argument](information.md#4-from-approximate-labels-to-exact-coordinates).
The error bit and the changed label on error cost $o(m)$.

The first $j$ corrected labels have joint entropy
$mH(P_j^*)+o(m)$. They determine $(P_j^*)^m$ up to conditional
entropy $o(m)$ by the chain rule. The same holds between $L_i$ and
$D^m$ at the specified layer. Use

$$
 d(A,B)\le\sqrt{H(A\mid B)}+\sqrt{H(B\mid A)}
$$

from the triangle through the joint report. Replacing each cumulative
report by its label prefix changes each flag distance by $o(\sqrt m)$.
By the Lipschitz property and the chain expansion, the resulting
weighted flags also change by $o(\sqrt m)$. Their pairings with
$Q^m$ change by $o(m)$ by polarization.

In one relabeling the corrected uniform labels become separate
coordinate blocks. On these coordinates weighted flags add coordinate
by coordinate, including for repeated uses of a coordinate. Here is
the [product argument](residual.md#3-independent-labels-for-the-layers).
Write $S(a)$ for the product path with real weights $a_j$ on the
full coordinate labels. By (O2), (O5) and the norm identity, separate
coordinate directions at either sign pair to zero, and opposite
jumps on one coordinate pair to minus the product of their norms.
By superadditivity $[S(a),S(b)]\ge\sum_j a_j b_j H(L_j)$.
Pairing against a single signed coordinate gives equality, since its
two opposite directions sum to zero and the two lower bounds cancel.
Varying only $a_j$ therefore gives a geodesic of speed
$\sqrt{H(L_j)}$. The upper distance estimate is Lipschitz addition
to the fixed other blocks, and the matching lower estimate comes
from pairing the difference against $L_j$ and using the
[four-point inequality](full-pairing.md#1-two-consequences-of-the-axioms)
with the fourth point zero. For fixed $b$ the excess over the dot
product is then nonnegative and concave in each $a_j$ on the whole
real line. It is constant in each and vanishes at $a=0$.
This proves isometry. Uniqueness of midpoints gives coordinatewise
addition.

Thus the corrected flag for $\widehat W$ is the sum of the corrected
flag for $W$ and the nonnegative differences on all coordinates.
Test against $Q^m$ and use superadditivity and (1). Keep just the
specified difference if needed. Undo the approximations, divide
by $m$ and use replication. This proves (3) and (4).

## 3. A variational inverse for a path

For any positive time $t$, put

$$
 M_t=\int_t^\infty H(P_s)\,ds.
$$

I claim

$$
 \sup_Q\big([Q,W]-tH(Q)\big)=M_t, \qquad
 \operatorname*{argmax}_Q\big([Q,W]-tH(Q)\big)=\{P_t\}
 \quad\text{if }t\text{ is not a jump}. \tag{5}
$$

Reports differing only by labels count as one. Enlarge the support
to contain $Q$, adding a final zero layer if needed. Let $B$ have
weights $(\alpha_i-t)_+$, and $\widehat W$ have weights
$\max(\alpha_i,t)$. By (3), the lift isometry (O6) and the chain
law,

$$
 [Q,W]\le[Q,\widehat W]=tH(Q)+[Q,B]
 \le tH(Q)+[T,B]=tH(Q)+M_t. \tag{6}
$$

For the second inequality, (3) also holds against a positive
weighted test such as $B$. Its proof is identical, since all added
coordinates have nonnegative pairing with $B^m$ by its expansion
as a positive chain and (1). Apply it to the two weights on the
chain through $Q,T$ that raise the indicator of $Q$ to that of $T$.
The lift equality follows by squaring the distances after lifting
both $B$ and $Q$ on the common support and expanding the two norm
changes. Indeed this gives

$$
 [Q\boxplus tT,B\boxplus tT]
 =[Q,B]+t[Q,T]+t[T,B]+t^2H(T).
$$

Superadditivity in the first slot bounds the left side below by
$[Q,\widehat W]+t[T,B]+t^2H(T)$, and superadditivity again gives
$[Q,\widehat W]\ge[Q,B]+t[Q,T]$. Hence equality holds throughout.
The report $P_t$ attains the bound by the entropy quantile
formula. If $t$ is not a jump, equality for $Q$ forces
$H(Q)=H(P_t)$ by applying the same bound at $t\pm\epsilon$ within
the same interval.

It remains to prove that equality forces $Q$ to be a function of
$P_t$. Otherwise some lower layer $\alpha_i<t$ has
$I(Q;P_i^*\mid P_{i-1}^*)>0$ by the chain rule, since the last
report $T$ includes $Q$. Abbreviate $A=P_{i-1}^*$ and $C=P_i^*$.
There is a value $a$ of $A$ of probability $p>0$ such that $C,Q$
are dependent given $A=a$.

Take $N$ independent copies and let $D$ be the value of $C$ in the
first position with $A=a$. If there is no such position, draw $D$
from the law of $C$ given $A=a$ on a fresh independent coordinate.
This is possible exactly since the probabilities are rational. Then

$$
 D\ \text{is independent of } A^N,\qquad
 H(D\mid C^N)\le (1-p)^N H(D).
$$

Importantly $I(D;Q_1)=\delta>0$ is independent of $N$. In the first
position, on $A_1=a$ the joint law is that of $C,Q$ given $A=a$.
Off this event the selected value is independent of $Q_1$ with the
same marginal law for $D$. The difference from the product of the
unconditional marginals is therefore $p$ times the nonzero conditional
difference on $A_1=a$.

On the replicated chain insert $(A^N,D)$ just after $A^N$ and
append $D$ to every report from $C^N$ onwards. Give the inserted
increment the same weight as the increment to $C^N$, both in $W^N$
and in $\widehat W^N$. Here superscripts on paths denote
unnormalized products. Each altered report changes in distance by
at most $\sqrt{(1-p)^NH(D)}$. The number of layers and weights are
fixed, so both flags change by $O((1-p)^{N/2})$. In this comparison
we keep the replicated weights of $\widehat W$ and add no weight on
the unused fresh coordinate. The modified lists may always be
completed by a zero-weight layer.

By (4) the two modified pairings with $Q^N$ differ by at least

$$
 (t-\alpha_i)[Q^N,D]\ge (t-\alpha_i)\delta/2>0
$$

using (1). The perturbation cost in those pairings is only
$O(\sqrt N(1-p)^{N/2})$. But the original pairings were equal
by equality in (6) and replication. This contradiction proves (5).

It follows that positive paths with identical flags coincide as
paths. The times outside the finite union of their jumps suffice,
by left continuity. Equal signed flags can first be lifted on a
common support by a large constant using (O6), proving the same
conclusion there.

## 4. Each positive time preserves independent joins

Return to the comparison hypothesis (2). The subscripts on pairings
are suppressed when the geometry is clear. Work on a fixed large
binary cube. If $P,Q$ are independent uniform reports, their joint
$J=(P,Q)$ is uniform. By (2) and superadditivity,

$$
 [W_J,W_P\boxplus W_Q]\ge H(P)+H(Q).
$$

Both squared norms are $H(P)+H(Q)$, so the flags coincide. Moreover
$[W_P,W_Q]=0$. Expand both weighted chains. All the indicator
pairings are nonnegative by (1), and each level of positive duration
has a positive coefficient. Thus the finest positive-time reports
of the two paths are independent by (1).

After adjoining unused coordinates, one relabeling puts these two
reports on separate blocks. Indeed their joint cell probabilities
are the products of the marginals, so the joint cells can be matched
to those in two independent copies of the underlying support.
Consequently (O5) identifies $W_P\boxplus W_Q$ with the product path.
By (5), $W_J$ equals that path at every positive time. Writing
$R_P(t)$ for the report of $W_P$ at time $t$, we have proved

$$
 R_P(t), R_Q(t)\text{ are independent},\qquad
 R_J(t)=(R_P(t),R_Q(t)). \tag{7}
$$

This conclusion concerns ordinary partitions. There is no unknown
scaling in it. In particular $R_P(t)$ is a function of $R_J(t)$
whenever uniform $J$ refines uniform $P$, by numbering the children
in each cell of $P$ to obtain an independent uniform complement.
The constant report has a constant replacement by (2) and (O2).

## 5. Uniform reports alone determine parallel copies

Fix $t$ and write $P'=R_P(t)$. Retain $n\ge3$ core bits $X$ and ten
extra bits. We claim that (7) alone gives a nonnegative integer $c_t$
and $c_t$ independent copies of the core cube such that every uniform
core report is read coordinatewise on this same list. Here zero
copies give the constant report.

We detail the change needed in the [proof for ordinary recodings](recoding.md).
There is no assignment on nonuniform reports at this fixed time, and
no entropy proportionality assumption. Use the masks $T,R$ of
[§3 of that proof](recoding.md#3-two-independent-masks-supply-a-common-group)
and let $U$ be all remaining bits. That section's group construction
uses only (7) for pairs of independent uniform reports. For clarity,
the inputs $T,R,S=T+R$ give a Latin square on the output alphabets.
For **every** Boolean $f$ of $U$, even a biased one, $T_f=T+f$ is
uniform and independent of $U$, and likewise for $R_f,S_f$. At each
value of $U'$ the masked alphabets are permutations of the unmasked
ones. The same regular group argument using
$T_f+R_g=S_{f+g}$ gives an elementary abelian group
$V=\mathbb F_2^{c_t}$ and labels $\phi_f$ with

$$
 T_f'=T'+\phi_f,\qquad
 \phi_{f+g}=\phi_f+\phi_g,\qquad \phi_f(u_0)=0
$$

at the chosen basepoint $u_0$. The trivial group is allowed.

The following observation replaces every use of a nonuniform output
in the rest of the argument. If $f$ is determined by a uniform
report $Y$ on $U$, then $\phi_f$ is a function of $Y'$. Indeed the
uniform report $(T,Y)$ determines the uniform $T_f$, so by (7) and
uniform refinement $T_f'$ is a function of $(T',Y')$. Fix $T'=0$,
which is possible at every $U'$. For fair $f$, $\phi_f$ is a
relabeling of $f'$. The uniform pairs $(T,f)$ and $(T,T_f)$ are
independent-coordinate descriptions of the same partition, so
fixing $T'=0$ also recovers $f'$ from $\phi_f$. Its law is uniform
on $V$ by independence of $T_f'$ and $T'$.

In particular, for independent fair $f,g$, use $Y=(f,g)$ to obtain
the table $\phi_{fg}=C_{f,g}(\phi_f,\phi_g)$ without using a report
$(fg)'$. The proof in
[§4](recoding.md#4-products-of-fair-bits-determine-a-boolean-ring)
now applies verbatim. It uses the tables on independent fair pairs,
their distributive identities on independent fair triples, and
additivity of the masked labels. It identifies $V$ with the Boolean
ring of $c_t$ bits under coordinatewise multiplication. In
[§5](recoding.md#5-remove-the-masks), the one independence test
involving a possibly biased $f$ of $X$ is that $\phi_f$ is independent
of $\phi_J$ for a spare bit $J$. This follows here by taking $Y=X$
in the observation above, since $X',J'$ are independent. Thus the
same calculation gives shifted labels $\psi_f$ preserving addition,
multiplication and constants for all Boolean functions of $X$. For
fair $f$ they are relabelings of $f'$.

The $n$ vectors $\psi_{X_i}$ are independent uniform vectors, so their
columns are the claimed independent copies. Any uniform report on a
binary cube has a power of two cells. Label its cells by a list of
independent fair bits and use (7) successively. Each bit is read
coordinatewise by the polynomial identity for $\psi$. This proves
the claim using only uniform reports.

## 6. Nested times cannot rearrange the copies separately

Choose two times $s>t$. Write $c=c_t$ and $d=c_s$. Every report
at time $s$ is a function of the corresponding report at time $t$,
so $d\le c$ by using any single bit. Suppose $d>0$ and fix one of
the $d$ output columns. For each core bit $i$, its value in this
column is $F_i(x)$ for some function of the $c$ earlier values
$x\in\mathbb F_2^c$. For distinct $i,k$, apply the same fact to
the fair bit $X_i+X_k$. Thus $F_i(x)+F_k(y)$ depends only on $x+y$
for all $x,y$, since all inputs occur. Setting one argument at a
time to zero and then varying both shows

$$
 F_i(x)=L(x)+a_i
$$

with a common nonzero linear functional $L$ and constants $a_i$.
Nonzeroness follows from fairness. Take three distinct indices
$i,k,l$ and use the fair bit $X_iX_k+X_l$. Then

$$
 (L(x)+a_i)(L(y)+a_k)+L(z)+a_l
$$

depends only on $xy+z$, where products of vectors are coordinatewise.
Set $z=xy$, then set either $x$ or $y$ to zero. This forces
$a_i=a_k=0$ and $L(xy)=L(x)L(y)$. Varying the indices removes all
the constants. A nonzero multiplicative linear functional on this
ring is projection onto one coordinate, as seen on the standard
basis idempotents. Different output columns must use distinct input
columns by independence.

There are finitely many reports on the fixed cube and each assigned
path has finitely many layers. Apply the result successively on the
intervals of constancy of all the paths. The columns can be ordered
once so each later list is an initial segment of the preceding one,
with the same order for every report. Hence there are independent
copies $X^{(1)},\ldots,X^{(c)}$ of the core cube and positive
weights $w_1,\ldots,w_c$ such that simultaneously for all uniform
core reports

$$
 W_P=\mathop{\boxplus}_{j=1}^c w_j P(X^{(j)}),
 \qquad \sum_j w_j^2=1. \tag{8}
$$

Indeed $w_j$ is the time the column disappears, and the path is
exactly the product path of these weighted copies by (O5) and
left continuity. Independent uniform words may be put on separate
coordinates in one relabeling. The norm of one fair bit in (2)
gives the last equality. In particular the initial list is nonempty.

## 7. The weights have no effect

For uniform $P,Q$ on the core, put $k=[P,Q]_1$. On the $c$ copies
write $P(a),Q(b)$ for their respective product paths with nonnegative
weights $a_j,b_j$. Superadditivity gives

$$
 E(a,b)=[P(a),Q(b)]_1-k\sum_j a_jb_j\ge0 .
$$

This excess is superadditive and positively homogeneous in each list
separately. Indeed the copies of $P$ alone can be put on independent
uniform coordinates, and likewise for $Q$ alone, so the product
isometry of §2 adds arbitrary weight lists on either side.
By replication $E(\mathbf1,\mathbf1)=0$. For any $a,b$ choose $M$
dominating every entry, split each constant $M\mathbf1$ into its
list and the nonnegative complement, and use superadditivity in
both variables. This gives $0\le E(a,b)\le E(M\mathbf1,M\mathbf1)=0$.
Apply (8) with $a=b=w$ to prove $[P,Q]_2=[P,Q]_1$.

Every pair of uniform reports on a binary cube fits in a core with
the required spare bits. To pass to all reports on such a cube,
use $m$ copies and replace each report separately by consecutive
equal bins of count $2^{\lfloor m H(P)\rfloor}$ in an ordering that
keeps its product cells contiguous. The two orderings may differ.
The replacement has variation of information $O(\sqrt m+1)$ with
the original product. Indeed a cell of length $l$ meets at most
$2+l/h$ bins of width $h$. The expected positive part of
$\log_2(l/h)$ is bounded by the standard deviation of the sum of
$m$ independent single-letter information values, plus one. This
bounds the conditional entropy of the bins given the original report
by $O(\sqrt m+1)$, and the reverse conditional entropy differs by
at most one. Thus the replacement costs $o(\sqrt m)$ in flag
distance in both geometries. Equality on the uniform pair, followed
by polarization, replication and division by $m$, proves equality
for the original pair.

Finally approximate any rational joint table by dyadic tables on
the same alphabet. Couple each approximation to the original by
matching the minimum mass in each cell and distributing the surplus
to deficits. The coupling has rational probabilities and can be
realized on one finite uniform support. Both disagreement
probabilities tend to zero, so both conditional entropies in each
comparison tend to zero. The distance estimate in §2 and
polarization give continuity. Joint laws determine pairings by
(O1) after adjoining spectators. This proves equality on all finite
supports.

The remaining issue is whether an arbitrary second object admits
the finite positive-path representations (2) inside the first.
The proof rules out an exact deformation by weighted paths.
It does not rule out a deformation by other flags or by sequences
of paths that reproduce the pairings only in the limit.

## 8. An intrinsic obstruction in every full object

There is a concrete reason why closing the path family under metric
midpoints cannot supply the missing representation theorem.
Let $P$ be AND, $Q$ the first coin, $p=H(P)=H_2(1/4)$ and
$k=[P,Q]$. For every $\lambda>0$ the flag

$$
 S=P\boxplus\lambda Q
$$

is **not the image of any admissible path**, even allowing signed
weights and arbitrarily many extra coordinates.

First suppose $S=W$ for a signed path. Choose a common finite support
with full report $T$ and $N$ outcomes. The replicated flag $W^m$ is
exactly $P^m\boxplus\lambda Q^m$. Indeed the two flags have equal
squared norms by replication, and their cross pairing is at least
that squared norm by testing the two summands separately and using
replication. In particular $W^m$ has nonnegative pairing with every
positive report by (1).

If the lowest weight $\alpha$ of $W$ were negative, let $A$ be
the last proper report before $T$ on its chain. In the construction
of §2 approximate just the layers through $A$, using bin counts
that are powers of $N$ at the same asymptotic rates. Their product
divides $N^m$, so the correction takes place inside the original
support power with no appended coordinates. Complete those uniform
labels by an independent uniform coordinate block $D_m$ numbering
the outcomes in each joint cell. Thus

$$
 H(D_m)=mH(T\mid A)+o(m).
$$

Keeping the common signed term $\alpha T^m$ fixed, replace the
earlier positively weighted indicators of the chain expansion by
the approximating prefixes. This changes the flag by $o(\sqrt m)$
as in §2. The replacement has weight $\alpha$ on $D_m$ in the
product chart, so $[W^m,D_m]=\alpha mH(T\mid A)+o(m)<0$ for large
$m$. This contradiction proves positivity.

Let $J=(P,Q)$, with $j=H(J)=3/2$. Every positive-time level of
$W$ is a function of $J$. Indeed append a spectator bit to the
common support. Every transposition of two points in a $J$-cell
fixes $P,Q$ and hence $S$ by equivariance and uniqueness of
midpoints. The path itself is then fixed by (5). For any two
original outcomes with the same $J$-value, swap their copies at
spectator value one while fixing spectator value zero. Each
original outcome's two copies had the same label. Invariance of
the partition forces the two original outcomes to have that same
label as well.

Besides the constant and $J$, the only coarsenings are $P,Q$ and
the singleton report $R$ for the other outcome in the same half
as the AND event. They are pairwise incomparable. Hence $S$ lies
on a chain through $J$ and at most one of these three reports, so
in particular $[S,J]=p+\lambda$. For the last equality, testing
the sum gives the lower bound, and the pairing against $J$ equals
that against $T$ for any such chain. The latter is exactly
$p+\lambda$ by testing against $T$ and its signed opposite.

If the chain uses $R$ with positive coefficient, choose a time
strictly inside that layer. By (5) and $H(P)=H(R)$ we get
$[S,R]>[S,P]$. But $R\boxplus\lambda Q$ has the same norm as
$S$ by exchange of the two outcomes within the half fixed by $Q$.
Consequently

$$
 [S,R]+\lambda[S,Q]\le [S,R\boxplus\lambda Q]\le\|S\|^2
 =[S,P]+\lambda[S,Q],
$$

a contradiction.

It remains that $S$ lies on a chain through $J,P$ or $J,Q$,
including the possibility of $J$ alone. In the first case the
three vectors $S,P,J$ lie in the two-dimensional span of their
entropy quantiles in the chain chart. Their Gram determinant
vanishes. The pairings $[S,P]=p+\lambda k$,
$[S,J]=p+\lambda$ and
$\|S\|^2=p+2\lambda k+\lambda^2$ show that this determinant is
$\lambda^2$ times the determinant of

$$
 \begin{pmatrix}
 p&k&p\\ k&1&1\\ p&1&j
 \end{pmatrix}.
$$

This computation is just a determinant identity on the numbers.
It assumes no joint Euclidean chart for $P,Q,J$. In the second
case the determinant for $S,Q,J$ is the displayed determinant
itself. Its two possible zeroes are

$$
 k=\frac{2p}{3}\ \pm\ \sqrt{\frac{p(1-2p/3)}{3}}.
$$

The smaller is below $0.19$, excluded by the
[four-outcome proof](four-point.md). The larger exceeds $0.8$,
excluded already by $k\le I(P;Q)=p-1/2$. This proves the obstruction
for every $\lambda>0$. Positive scaling also excludes every interior
point of the geodesic between $P$ and $Q$.
