# The full realization space of a two-score geometry

**Graviterra** · Independent composition

[Shelling realization spaces](SHELLING-SPACES.md) · [Two-score order types](DEEP-TWO-SCORES.md) · [Convex geometries](THEOREM.md)

A convex geometry can determine its irredundant generators perfectly
and still admit a topologically complicated space of numerical scores.
With two primitive scores, we can describe the **whole realization space**
of certain geometries exactly, including all allowed collinearities.

**Theorem 1.** Let $\chi$ be any realizable uniform planar order type
on $n\ge3$ labeled points. Let $\mathcal R(\chi)$ denote its realization
space with one positively oriented triangle fixed, using a signed
orientation convention. There is a two-score convex geometry $C_\chi$
on the same labels, with closed singletons and only pair premises for
nontrivial minimal implications, for which the space of all finite real
score tables is semialgebraically homeomorphic to
$$
 \boxed{\displaystyle
 \mathcal S(C_\chi)\ \cong\
 \{+,-\}\times\mathcal R(\chi)\times\mathbb R^5\times[0,\infty).}
 \tag{1}
$$
The first factor records the two possible orders of the first score.
Interchanging the two primitive scores swaps these copies. Tables with
no collinear triples correspond exactly to replacing the last factor by
$(0,\infty)$. Thus after specifying one order, or identifying tables
that differ by exchanging the tests, the realization space strongly
deformation retracts onto a copy of $\mathcal R(\chi)$ in general
position. It also strongly deformation retracts onto the locus where
**some three points are collinear**, by contracting the last factor
to zero. Allowing collinearities never joins separate components here.

In particular, **every finite simplicial complex with nonempty geometric realization occurs up to
homotopy** with an order specified. Without specifying the order, the
construction gives two disjoint copies of that homotopy type. This is a
statement about labeled alternatives. There is no quotient by permutations
of the labels. A fixed order can itself have many connected components.

The argument uses the sign construction from
[the two-score recognition proof](DEEP-TWO-SCORES.md#2-recognition-via-planar-order-types).
The additional step is a global coordinate for collinearities. It turns
all the tolerated equalities into the endpoint of a single interval.

## 1. Which signs does the closure record?

A table consists of points $P_i=(x_i,y_i)$. A word scores
$a x_i+b y_i$ for nonnegative integer counts $a,b$ with $a+b>0$.
The closure of $S$ contains those labels that never strictly beat
every member of $S$ on one word. The empty set is closed.

Closed singletons force strictly opposite orders of the two coordinates.
In increasing first-coordinate order, write
$$
 r_{ij}=\frac{y_i-y_j}{x_j-x_i},\qquad
 [i,j,k]_P=\det(P_j-P_i,P_k-P_i).
$$
On $i<j<k$, the middle point can beat both endpoints precisely if
$r_{ij}<a/b<r_{jk}$ for some positive integers $a,b$. By density of
rationals, this is equivalent to $[i,j,k]_P<0$. Hence
$$
 j\in C(\{i,k\})\quad\Longleftrightarrow\quad [i,j,k]_P\ge0.
 \tag{2}
$$
A candidate outside the range of the set wins on a primitive test. For
a candidate in the range but outside the set, use the largest lower bound from its left and
smallest upper bound from its right. The corresponding pair alone
determines feasibility. Thus (2) determines all closures, and every
minimal nontrivial premise set has two members. For clarity,
anti-exchange also follows directly. If two distinct points outside a
closed set generated one another over it, there would be a word on
which the first strictly beat the set. On that word both would have to
tie above the set. The same would hold in a neighborhood of the
frequency by continuity and density, forcing identical coordinates.

Choose a hull vertex of a realization of $\chi$ and call it 0. Relabel
the rest $1,\ldots,m$, where $m=n-1$, in angular order at that vertex
so that $\chi(0,i,j)=+$ whenever $1\le i<j\le m$. This is possible
because all the rays lie in an angle of less than $\pi$. On the order
$0<1<\cdots<m$, let (2) add $j$ from $\{i,k\}$ exactly when
$\chi(i,j,k)=+$. Define $C_\chi(S)$ to contain $S$ and all additions
from pairs in $S$. Sections 2 and 3 show it is realized by scores, so
this indeed defines a convex geometry.

In any realizing table, $i\in C_\chi(\{0,j\})$ for $0<i<j$. Thus $i$
must lie strictly between 0 and $j$ in the first-coordinate order. If
$x_0<x_1$, these relations force the displayed order, and if $x_0>x_1$
they force its reversal. The two parts are both open and closed in the
score space. Test exchange identifies them. We work with the displayed
order henceforth. An increasing triple with sign $+$ must have
nonnegative determinant and one with sign $-$ must have strictly
negative determinant. These conditions and the two strict coordinate
orders suffice by (2).

## 2. An exact chart for affine order types

Use affine normalization
$$
 Q_0=(0,0),\qquad Q_1=(1,0),\qquad Q_m=(0,1)
$$
in $\mathcal R(\chi)$. Fixing any other positive triangle gives a
homeomorphic space by the unique affine change of frame. Write
$Q_i=(u_i,v_i)$ for $1\le i\le m$. The signs with label 0 imply
$u_i,v_i>0$ for $1<i<m$. Change variables to
$$
 X_i=\frac{v_i}{u_i+v_i},\qquad
 z_i=\frac{1}{u_i+v_i}-1 .
$$
Then
$$
 0=X_1<X_2<\cdots<X_m=1,\qquad z_1=z_m=0,\quad z_i>-1.
 \tag{3}
$$
Indeed $X_j-X_i=\det(Q_i,Q_j)/((u_i+v_i)(u_j+v_j))$.
The signs on triples omitting 0 are unchanged. To see this, in
homogeneous coordinates $(1,u,v)$ the transformation before division
is $(1,u,v)\mapsto(u+v,v,1-u-v)$, of determinant one. The inverse
uses $Q_i=((1-X_i)/(1+z_i),X_i/(1+z_i))$.

Let $Z^\circ$ be the space of $(X,z)$ obeying the orders and endpoint
equalities of (3), with the prescribed **strict** signs of $\chi$ on
all triples from $1,\ldots,m$, and with no lower bound on the $z_i$.
Then
$$
 \mathcal R(\chi)\ \cong\ Z^\circ .
 \tag{4}
$$
Indeed put $b(z)=\max_i(-z_i)\ge0$. Scaling all heights by the same
positive constant preserves all determinant signs. The map
$z\mapsto z/(1+b(z))$ takes the unrestricted heights homeomorphically
to those with $b<1$, with inverse $z\mapsto z/(1-b(z))$ there.

## 3. All score tables in the chosen order

Let $Z$ allow the positive signs of $Z^\circ$ to become zero. For
a score table in the displayed order, use
$$
 x_i=A+B X_i,\qquad y_i=C+z_i-MX_i\qquad(1\le i\le m)
 \tag{5}
$$
with $A=x_1$, $B=x_m-x_1>0$, $C=y_1$ and $M=y_1-y_m$. This
uniquely determines the coordinates in $Z$. Conversely all signs on
these labels are as required, since (5) multiplies determinants by $B$.
The second-coordinate order is precisely
$$
 M>L(X,z):=\max_{1\le i<j\le m}\frac{z_j-z_i}{X_j-X_i}\ge0.
$$
Write $X_0=-d$ for $d>0$ and also use (5) for label 0.
For $1\le i<j\le m$, the sign constraint $[0,i,j]_P\ge0$ means
that $z_0$ lies on or above the line through $(X_i,z_i),(X_j,z_j)$
evaluated at $-d$. Thus it is enough and necessary that
$$
 z_0\ge F(X,z,d):=
 \max_{1\le i<j\le m}
 \left(z_i+(-d-X_i)\frac{z_j-z_i}{X_j-X_i}\right).
$$
Using $i=1,j=m$ gives $F\ge0$, so $y_0=C+z_0+Md>C$ automatically.
This also shows existence, since (4) provides interior labels and
one may always choose $M>L$, $z_0>F$.

The coordinates $A,C,B,M-L,d,z_0-F$ give the following exact product
for this order,
$$
 \mathcal S_+(C_\chi)
 \ \cong\ Z\times\mathbb R^2\times(0,\infty)^3\times[0,\infty).
 \tag{6}
$$
All formulas and their inverses are continuous semialgebraic maps.
General position requires both $(X,z)\in Z^\circ$ and $z_0-F>0$.

## 4. All the weak signs give one interval endpoint

If no triple among $1,\ldots,m$ has positive prescribed sign, then
$Z=Z^\circ$ and (1) follows from (4) and (6). Otherwise, for each
such increasing triple $T=(i,j,k)$ of either sign put
$$
 V_T=(X_j-X_i)(X_k-X_i)(X_k-X_j)>0,\qquad
 f_T(X,z)=\frac{[i,j,k]_{(X,z)}}{V_T}.
$$
The height vector $q_i=X_i(X_i-1)$ vanishes at the two endpoints.
The Vandermonde determinant gives the same translation for **every**
triple,
$$
 f_T(X,z+tq)=f_T(X,z)+t.
 \tag{7}
$$
For $(X,z)\in Z$, put $\ell=\min_{\chi(T)=+}f_T(X,z)\ge0$ and
$u=z-\ell q$. Then $(X,u)$ belongs to the subset $U$ of $Z$ where
the positive minimum equals zero. For fixed $(X,u)\in U$, the entire
range of $\ell$ that recovers a member of $Z$ is
$$
 0\le\ell<H(X,u),\qquad
 H(X,u)=\min_{\chi(T)=-}(-f_T(X,u))>0
$$
when there are negative signs. If there are none, all $\ell\ge0$
are allowed. In the finite case use the new coordinate
$t=\ell/(H-\ell)$ with inverse $\ell=Ht/(1+t)$, and otherwise use
$t=\ell$. This gives a homeomorphism of pairs
$$
 (Z,Z^\circ)\ \cong\ U\times\big([0,\infty),(0,\infty)\big).
 \tag{8}
$$

In (6), the two nonnegative coordinates now are $t$ and $z_0-F$.
Their quadrant is semialgebraically homeomorphic to a half-plane by
$$
 (v,w)\mapsto(v-w,\min(v,w)),\qquad
 (a,b)\mapsto(b+\max(a,0),b+\max(-a,0)).
$$
Both coordinates are positive precisely in the interior of that
half-plane. One freely positive coordinate from (6), together with
$U$, supplies the factor $Z^\circ$ by (8). The remaining free
coordinates give $\mathbb R^5$ using the semialgebraic homeomorphism
$r\mapsto r-1/r$ from $(0,\infty)$ to $\mathbb R$. This proves (1)
and the assertion on general position by (4). Contracting the last
two factors of (1) to $(0,1)$ gives the promised strong deformation
retraction. $\square$

**A classification for arbitrary fixed orders.** Suppose any two-score
geometry with closed singletons on $m\ge2$ labels is given together
with an order realized by its first scores. Read its signs on increasing
triples from (2), using $+$ for membership, and adjoin a *formal*
label 0 with all $\chi(0,i,j)=+$ for $i<j$. This is a realizable
uniform planar order type. Indeed the original scores give a member
of $Z$ by (5), (7) permits making its weak signs strict, and the inverse
chart in Section 2 supplies the normalized affine realization.
No score for the formal label is required. Repeating (6) without
$d,z_0-F$ and applying (8) gives the complete fixed-order space
$$
 \boxed{\displaystyle
 \mathcal S_{\rm order}\ \cong\
 \begin{cases}
 \mathcal R(\chi)\times\mathbb R^4,&\text{if all subsets are closed},\\
 \mathcal R(\chi)\times\mathbb R^3\times[0,\infty),
    &\text{otherwise}.
 \end{cases}}
 \tag{9}
$$
The second case is exactly the presence of some positive prescribed
sign on the original labels, by (2). Thus normalized uniform order
types also account for the topology in the reverse direction. An
arbitrary geometry may permit more than the two orders in Theorem 1.

## 5. Universality and the normalization convention

We use the uniform case of Mnëv's universality theorem, as stated in
[Adiprasito, Padrol and Theran, Theorem 2.4](https://arxiv.org/pdf/1406.7831#page=7).
Every open primary basic semialgebraic set over the integers is stably
equivalent, hence homotopy equivalent, to a realization space of a
uniform rank-three oriented matroid. Here are details of the passage
from this result to the affine convention in (4).

Use labeled three-dimensional vector columns modulo invertible linear
changes of basis. Any fixed ordered basis of columns can be set equal
to the standard basis, giving a continuous global normalization. Choose
one label 0 and a second label 1. Reverse individual remaining columns
if needed to make every determinant on $(0,1,i)$ positive. These
reversals give homeomorphisms of realization spaces. In the quotient
plane by column 0 the remaining vectors after 1 now lie in the same
open half-plane bounded by the line of 1. They have distinct directions
by uniformity. Their angular order, determined by their pair signs
with 0, allows the numbering $\chi(0,i,j)=+$ for all $1\le i<j\le m$.

Normalize columns $0,1,m$ to the standard basis in that order. An
interior column $(a_i,b_i,c_i)$ has $b_i,c_i>0$ by the signs with
0. Write this column as
$$
 t_i(z_i,1-X_i,X_i),\qquad
 t_i=b_i+c_i>0,\quad X_i=c_i/t_i,\quad z_i=a_i/t_i.
$$
With $t_1=t_m=1$, the endpoint columns satisfy the same formula.
The transformation $(1,X,z)\mapsto(z,1-X,X)$ has determinant one.
Thus signs on triples omitting 0 are exactly the strict signs in
$Z^\circ$, and signs with 0 give exactly increasing $X_i$. The vector
realization space is therefore
$Z^\circ\times(0,\infty)^{m-2}$, homotopy equivalent to
$\mathcal R(\chi)$ by (4). This argument also produces an affine order
type from the reoriented vector data.

For completeness we show directly that every finite simplicial
complex $K$ with nonempty realization has the homotopy type of an open
primary basic semialgebraic set over the integers. Number its vertices
$1,\ldots,k$. Use the open
probability simplex $x_i>0$, $\sum x_i=1$, eliminating the last
coordinate. Put $\delta=1/(2k)$, $M=8k^2$, $\eta=1/(4M)$. Define $E$
by requiring
$$
 \sum_{i\in F}1/x_i>M
 \quad\text{for every minimal nonface }F\text{ of }K.
$$
Clearing the positive denominators yields strict integer polynomial
inequalities. Each such $F$ has a coordinate $x_i<\delta$, since
$k/\delta<M$. Hence
$$
 p(x)_i=\frac{(x_i-\delta)_+}{\sum_j(x_j-\delta)_+}
$$
maps $E$ continuously to the realization $|K|$ in the closed simplex.
The denominator is positive since $k\delta<1$. A map back is
$j(y)=(1-\eta)y+\eta\mathbf1/k$. Every nonface has at least one
coordinate vanishing on $y$, so $j(y)\in E$. The segment from $y$ to
$p(j(y))$ stays in its face because the latter point has support
contained in that of $y$.

Finally join $x$ to $w=j(p(x))$ by a straight segment. For a fixed
minimal nonface $F$, if some $x_i<1/M$ there, then $w_i=\eta/k<1/M$
and its reciprocal suffices throughout the segment. Otherwise all
$x_i\ge1/M$ on $F$. The sum of reciprocals on $F$ is convex on the
segment, with derivative at the start
$$
 \sum_{i\in F}1/x_i-\sum_{i\in F}w_i/x_i^2
 \ >\ M-\delta^{-2}-\eta M^2>0,
$$
since $p(x)_i$ vanishes at $x_i\le\delta$. The inequality therefore
holds on the whole segment in this case as well. This proves the
homotopy equivalence $E\simeq |K|$. Applying Mnëv's theorem and (1)
gives the claimed universality.

These are written proofs for finite exact scores and the all-degree
closure. The ambient topology is that of the ordinary Euclidean
coordinates on the tables. The product descriptions do not prescribe
a common finite cutoff or a common collection of numerical maxima.
