# Switching affine readings around a cycle

[Four-support geometry](fourreadings.md) · [Binary count test](switch.md#when-a-single-binary-height-suffices-for-all-four-lists) · [Seventeen labels](switch.md#the-algebraic-configuration)

A common first height can recover local binary readings even when their
numbers of ones disagree at shared sites. After subtracting an affine
function, the remaining choices are signs. We give an exact cycle test
for this recovery and a sufficient condition for finishing the lift.
An 18-label example passes despite unequal counts. A 20-label example
fails on a triangle, yet changing a single further entry gives a rational
hollow lift. Both examples lie below the extremal size in dimension six.

The cycle argument comes from [switching pairs of chemical subunits](https://github.com/graviterra/stereolib/blob/f4f943837ac8c4cbaae58e896f746ec5a648baa6/docs/papers/alkene-network-switching.md#the-rule-for-a-network).
The relevant Lean results are [recovery from path signatures](../../../validation/ring-chronology/AlkeneNetworkSwitching.lean#L45-L77),
[closure around a spanning forest](../../../TetraStereo/Combinatorics/UniversalPathLoop.lean#L60-L83)
and [assembly from local frames](../../../TetraStereo/Combinatorics/UniversalPathGluing.lean#L51-L71).
The application here is a written proof.

## The affine switching test

Let the columns $P_a$ of a finite rational matrix $P$ give projected
sites in affine dimension four. Include a constant row. A support is
**active** for a rational matrix if it has at least two labels and two
vectors on it have the same image under the matrix, one a strictly
positive probability vector and the other a signed integral vector of
sum one.
Let $J_1,\ldots,J_4$ be lists of labels, each containing all labels over
each of its sites. Assume the following.

* Five sites $o,p_1,\ldots,p_4$ are affinely independent and each has one
  label. The list $J_i$ lies in the affine span of $o$ and the $p_j$ with
  $j\ne i$, and contains all four of these labels.
* A binary row $r_i$ on $J_i$ reads zero at $o$ and one at the three
  $p_j$ in its list. For each pair of lists some common site has exactly
  two labels, separated by both readings.

These assumptions hold in the [paired case with an occupied common point](switch.md#what-happens-on-the-triple-intersections)
after complementing readings as needed. Write $L$ for the affine function
with $L(o)=0$ and $L(p_j)=1$ for all four $j$.

We ask for a rational row $b$ on the union, nonzero rational scalars
$\lambda_i$, rational affine functions $f_i$ and permutations $\pi_i$
within the sites of each list such that

$$
 b(a)=\lambda_i r_i(\pi_i a)+f_i(P_a)\qquad(a\in J_i). \tag{1}
$$

The permutations may differ between lists. At a shared site $v$ let
$A_{iv}$ be the multiset of $r_i(a)-L(v)$ over its labels. For every
pair of lists form

$$
 C_{ij}=\bigcap_{v\text{ shared by }i,j}
 \{\delta\in\{1,-1\}: A_{iv}=\delta A_{jv}\}.
$$

Reject if any $C_{ij}$ is empty. For a singleton $C_{ij}=\{\delta\}$
draw the edge $ij$ with sign $\delta$. Draw no edge when both signs work.

**Theorem.** Equation (1) is soluble exactly when no pair was rejected
and the product of the signs around every cycle of this graph is $1$.

**Proof.** Given a solution, subtract from $b$ its affine interpolant $F$
on the five specified sites. On each list $f_i-F=-\lambda_i L$ by the
four spanning sites there. At a shared split pair, the absolute difference
of the two values of $b$ is both $|\lambda_i|$ and $|\lambda_j|$. Thus
all four moduli are equal. Dividing by this common modulus gives signs
$\epsilon_i$ such that the multisets $\epsilon_i A_{iv}$ agree at every
shared site. Every edge sign now equals $\epsilon_i\epsilon_j$, proving
the cycle condition.

Conversely, start with sign $1$ at a root in each component and multiply
edge signs along a spanning tree. Every other edge gives the required
product $\epsilon_i\epsilon_j$ by its cycle with the tree. Pairs with no
edge allow either product. At each site assign the common multiset to its
labels in any order, choosing the local permutations to match that order.
Adding back $L$ gives

$$
 b(a)=L(P_a)+\epsilon_i\big(r_i(\pi_i a)-L(P_a)\big). \tag{2}
$$

This works also at sites on three or four lists, since the same multiset
can be ordered once for all of them. $\square$

At $L(v)=1/2$ a negative sign complements the binary values. Away from
that level the same operation takes a value $r$ to $2L(v)-r$, which can
lie outside $\{0,1\}$. Thus the recovered height need not be binary.

## Finishing with one more height

Suppose that every $P$-active support is contained in a list. Let $Y$
be two height rows over a characteristic-zero field $K$. Assume $(P,Y)$
is [admissible](README.md#what-must-be-proved), so on every support the
rational-valued rows in the restricted $K$-row span exclude a comparison.
Assume $r_i=\ell_i Y+g_i P$ on $J_i$ with $\ell_i$ a nonzero height
covector and $g_i$ a row over $K$.

For every $I\subseteq J_i$ active on $(P,r_i)$ put

$$
 D_{iI}=\ker_{\mathbb Q}((P,r_i)|_I),\qquad
 Z_i=\sum_{I}\{d\in D_{iI}:Yd=0\},
$$

extending all vectors by zero. Let $M$ consist of labels in at least two
lists. Assume

$$
 Z_i\cap\mathbb Q^M=0\qquad\text{for each }i. \tag{3}
$$

**Corollary.** Under these hypotheses, if the cycle test passes, there
is a rational hollow lift with the same projection and populations.

**Proof.** In each list transport the original columns and all the spaces
above by $\pi_i$. This preserves (3). On that list $(P,b)$ and the
transported $(P,r_i)$ have the same row span by (1). Hence the active
supports and kernels for the first height are exactly the transported
ones. In the rest of this proof use the transported order in each list.

On each such $I$ admissibility supplies a rational-valued row $w$ in the
old evaluation space outside the span of $(P,r_i)|_I$. Otherwise the
comparison witnessing activity would already violate admissibility.
There is room for just one further independent row since $\ell_i\ne0$.
Thus on $D_{iI}$ the kernel of $w$ equals $D_{iI}\cap\ker Y$ and has
codimension one. Choose $d_{iI}\in D_{iI}$ with $Yd_{iI}\ne0$. It lies
outside $Z_i$.

Seek a rational row $y$ annihilating every transported $Z_i$. Its values
on $M$ are free by (3). Indeed on each list extend the prescribed values
on shared labels by zero on $Z_i$ and then by linear extension to the
remaining coordinates. The private labels of different lists are disjoint.
In particular any local solution on one list extends to a global one.
So for each $d_{iI}$ the condition $yd_{iI}\ne0$ is attainable, and
avoiding finitely many proper subspaces attains them all at once. On each
$D_{iI}$ the restriction of $y$ agrees with a nonzero multiple of $w$.
Hence $(P,b,y)|_I$ spans the full old evaluation space over $K$ and
excludes every remaining comparison. Labels outside the union can take
arbitrary rational heights by the covering assumption. $\square$

In the paired branch one can use [hypothesis (4) of the deletion theorem](exchange.md#paying-for-the-exceptional-equations-with-at-most-three-labels)
in place of (3). Here are the details for this reduction. The labels $R$
on at least three lists are the union of the triples $T_j$, each consisting
of $o,p_j$ and a split pair at a third site $q_j$ on their line. The four
spaces $Y(\ker_{\mathbb Q} P|_{T_j})$ are independent rational lines by
the [shape theorem](fourreadings.md#when-one-deletion-does-not-suffice-by-the-rank-test).
Hypothesis (4) puts every vector in $Z_i\cap\mathbb Q^M$ on $R$. Split it
by the two levels of $r_i$. Each part still belongs to $Z_i$ since every
active support on $(P,r_i)$ lies on a single level. Split each part over
the incident triples, adjusting the coefficient at $o$ in each piece to
give sum zero. The four independent projected directions from $o$ ensure
each piece is a projected relation. The four independent height images
then force each piece to have zero height image. A piece uses at most $o$,
$p_j$ and one label at $q_j$. Those three lifted labels are affinely
independent since a binary affine reading takes both values on them and
the three projections are distinct. Hence every piece vanishes, proving
(3).

## Eighteen and twenty labels

Use the [seventeen-label array](switch.md#the-algebraic-configuration)
over $K=\mathbb Q(s)$ with $s^2=-3$ and $t=(1-s)/2$. In five coordinates
of sum four, $o=p_5=4e_5$, $p_j=4e_j$, $q_j=2e_j+2e_5$ and
$c_i=\mathbf1-e_i$ for $1\le i,j\le4$. The lists $J_i$ consist of the
labels with $x_i=0$. Here $L(x)=(4-x_5)/4$. The four directions are

$$
 \ell_1=(1,0),\quad\ell_2=(0,1),\quad
 \ell_3=(t,1-t),\quad\ell_4=(1-t,-t).
$$

Use zero heights at the corners and heights $\pm u_j/2$ at $q_j$, with

$$
 (u_1,u_2,u_3,u_4)=\big((s,-1),(1,s),(1,-1),(1,1)\big).
$$

Write $\sigma_{ij}=\ell_i u_j$ for $i\ne j$. At $c_i$ use
$Y(c_i)=-\tfrac14\sum_{j\ne i}\sigma_{ij}u_j+\eta_i$, where $\eta_i$
is any nonzero vector in $\ker\ell_i$. On $J_i$ the reading
$r_i=\ell_iY+L$ is zero at $o,c_i$, one at the other corners and
separates each incident pair. The signs are

$$
 \begin{pmatrix}
 *&1&1&1\\
 -1&*&-1&1\\
 1&-1&*&1\\
 -1&-1&1&*
 \end{pmatrix}.
$$

For **18 labels** take the arrow $1\to2$. For **20 labels** take
$1\to2$, $2\to3$ and $3\to1$. For each arrow $i\to j$, write
$\{k,l\}=\{1,2,3,4\}\setminus\{i,j\}$. Add one label at

$$
 v_{ij}=e_k+e_l+2e_5=\tfrac12(q_k+q_l),\qquad
 \ell_iY(v_{ij})=-\tfrac12,\qquad \ell_jY(v_{ij})=\tfrac12.
$$

The two covectors are independent, so this determines the height. The
new site is in exactly $J_i,J_j$ and reads zero on the former and one on
the latter.

### Admissibility and the child kernels

A projected comparison has a nonnegative integral mean of sum four, so
some coordinate vanishes on its support. The fifth facet has only four
independent corners. Thus the four lists cover all active supports. Each
is active since $c_i$ lies in the relative interior of the simplex of its
four corners. One can give every other label a sufficiently small positive
weight and adjust the corner weights to keep this mean.

On $J_i$ any surviving comparison lies on a single binary level. For
$h\ne i$ the heights at $q_h$ on the lower and upper levels are
$-\sigma_{ih}u_h/2$ and $\sigma_{ih}u_h/2$. For an arrow $i\to j$ the
sign table gives

$$
 \sigma_{ik}\sigma_{jk}+\sigma_{il}\sigma_{jl}=0 .
$$

Consequently the mean of the two lower heights at $q_k,q_l$ on $J_i$
reads zero under $\ell_j$, whereas $Y(v_{ij})$ reads $1/2$. Likewise
the mean of the two upper heights on $J_j$ reads zero under $\ell_i$,
whereas $Y(v_{ij})$ reads $-1/2$. Both possible midpoint relations
therefore have nonzero height image.

* At level zero a support containing $c_i$ would have all four coordinates
  other than $x_i$ positive in its integral mean. All four would be one.
  The fifth coordinate is one only at $c_i$ and larger everywhere else on
  this level, forcing that label alone. The remaining list consists of $o$
  and three lower midpoints, independent in projection, with at most one
  outgoing arrow. Adding its label gives just the projected midpoint
  relation checked above.
* At level one the fifth coordinate is zero on the corners and two on
  the upper midpoints and any incoming arrow. Its signed mean is even.
  Thus a comparison uses only corners or only the latter list. The corners
  are independent. The three upper midpoints are independent in projection
  and at most one incoming arrow adds just the other midpoint relation.

Every possible surviving support thus has independent lifted columns.
All label indicators are rational-valued rows on it, precluding a comparison
on the full evaluation space. This proves admissibility and gives the
stronger conclusion $Z_i=0$ for every $i$.

The additions leave the original pairs and all their signs intact.
The $u_j$ form a rational basis of $K^2$. A global rational-valued row
would have to read all four differences rationally, forcing its height
part to vanish. Thus the full rational projection still has dimension
four. On each list the incident $u_j$ span $K^2$ over $K$ and have
rational rank three. A second independent rational gain would inject
their rational span into $\mathbb Q^2$, which is impossible. The four
lists therefore have deficiency one. Retaining the ordered pair readings still
[forces a square root of $-3$](rigid.md#necessity-from-the-eight-corner-labels).

### The cycle test and a replacement

At every $q_j$ the centered multiset is $\{-1/2,1/2\}$. The shared
corners have centered value zero. These sites allow both signs. Each
new singleton has $L=1/2$ and opposite centered values on its two lists,
forcing a negative edge.

For 18 labels the ordinary binary count test fails at $v_{12}$.
Taking $\epsilon_2=-1$ and all other signs positive solves (1).
For 20 labels the three required negative edges have product $-1$.
No height of the form (1) exists, even allowing arbitrary within-site
permutations, scales and affine corrections.

**One further change suffices.** Use the same signs as for 18 labels
and align each pair by permutations, assigning its two labels the values
zero and one in (2). In the triangle the prescriptions agree at $v_{12}$
and $v_{23}$, with respective values zero and one. At $v_{31}$ put
$b=0$, keeping the prescription from $J_3$ and changing the single
entry from $J_1$. Use (2) at all other labels.

For both examples take the second height $y$ to be the indicator of all
centers and all added singletons. A comparison must stay at one value of
$y$. At $y=0$ the row $b$ is binary. Its zero level consists of $o$ and
one label at each $q_j$, independent in projection. Its one level splits
by the even fifth coordinate into the four corners or the four midpoints,
each list independent. At $y=1$ the fifth coordinate takes the consecutive
integer values one and two, so a comparison stays among centers or among
added singletons. In either case the first four coordinates are distinct
binary vectors. Coordinatewise integrality forces just one label. This
proves that $(P,b,y)$ is rational hollow. $\square$

The negative triangle rules out simultaneous recovery of the specified
rows by (1). The explicit lift shows why that obstruction alone cannot
exclude rational replacement.
