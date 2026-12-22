# How many copies does it take to disprove a dependency?

**Graviterra** · Independent composition

[Sharper three-level estimate](TERNARY.md) · [Convex geometries](THEOREM.md) · [Score levels](CHANNELS.md) · [Prefix criteria](BOUNDS.md)

Suppose every pair of alternatives can be distinguished in a single
trial. Suppose also that **every subset is closed** in the limiting
convex geometry. How long might it take to show that one specified
alternative is indispensable?

* With $r$ primitive tests taking values in $\{0,1,2\}$, the worst
  finite cost against at most $r$ rivals has logarithm
  $\tfrac12 r\log r+O(r)$. This holds even under both assumptions above.
  The [later construction](TERNARY.md) improves the error to $o(r)$,
  giving the leading constant for the $r$th root of the cost.
* A single family of test rankings can exhibit radically different
  costs. With 15 tests on 16 alternatives, the same rankings give a cost
  at most 9, exactly 21,913,095, or infinite, depending on one gap between
  consecutive score levels.
* Near a threshold where the candidate becomes permanently redundant,
  an algebraic degree can govern the copy cost. We prove a power law
  and realize every exponent $1-1/h$, $h\ge2$. In these examples the
  only unresolved question after a short prefix is whether **one rooted
  circuit** will persist forever.
* The [four-label experiment](#four-labels-and-the-exact-sequence-of-costs)
  gives an exact sequence of costs starting at 3, 7, 17, 41 and 99.
  [Changing one row](#5-the-missing-direction-can-change-the-exponent)
  keeps the same limiting closures and changes the divergence from
  inverse square root to inverse linear.

These are written results for exact scores, with all concatenations
available. The primitive tests have unit cost and a word has the sum
of its primitive scores. A family reports the maximum over its members.
Equivalently one can use split filtrations over any field, assigning the
primitive scores as weights of a common basis and observing all cuts.
All matrix inequalities below are entrywise over the reals.

## 1. Integer counts and a general upper bound

Take $r\ge1$ primitive tests. Fix a candidate $x$ and $m\ge1$ rivals $y_1,\ldots,y_m$. Set
$D_{ij}=s_j(x)-s_j(y_i)$ for primitive test $j$. Write
$$
 \tau(D)=\min\{\mathbf1^{\mathsf T} c:
     c\in\mathbb Z_{\ge0}^{r},\ Dc>0\},
$$
with minimum $+\infty$ if there is no such $c$. The counts of each
primitive test specify the word, so this is exactly the first degree
that distinguishes the rivals from the rivals with $x$ adjoined.
For $m\ge1$ the strict inequalities force a nonempty word.

Suppose all scores are in $\{0,1,2\}$ and $\tau(D)$ is finite.
For $k=\min(m,r)$ we have
$$
 \tau(D)\le k (2\sqrt{k})^k. \tag{1}
$$
Indeed minimize the sum of coordinates on the real polyhedron
$c\ge0$, $Dc\ge\mathbf1$. A nonempty sublevel of the objective is
compact, so an optimal vertex exists. If $p$ coordinates are positive,
there must be $p$ independent tight rival constraints on those
coordinates. Thus $p\le k$. Solve those equations by Cramer's rule
and multiply by the absolute determinant. The resulting nonnegative
integer vector still wins, since the determinant is a nonzero integer.
Each numerator is bounded by $(2\sqrt p)^p$ by Hadamard's determinant
inequality. Summing gives (1).

When the candidate scores one on every primitive test, the 2 in
$(2\sqrt k)^k$ can be omitted. In that case every matrix with entries
in $\{-1,0,1\}$ occurs. Give rival $i$ score $1-D_{ij}$ on test $j$.

## 2. An exact family with a long delay

The construction uses the idea of a bounded-entry matrix with a large
inverse. For related results on threshold weights see
[Alon and Vũ on anti-Hadamard matrices](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf).
Here we need the signs of the inverse, an exact optimal word, and
exposure of all the other labels. We verify those properties directly.

Take $n\ge4$ a power of two and $r=2n-1$. Let $H$ be a Hadamard
matrix of order $n$ with first row and first column all ones. Such a
matrix is obtained by starting with $(1)$ and repeatedly replacing
$H$ by $\left(\begin{smallmatrix}H&H\\H&-H\end{smallmatrix}\right)$.
Write $h_j$ for column $j$ and set
$$
 P=\operatorname{diag}(h_n),\qquad
 X=[h_1,\ldots,h_{n-1}],\qquad
 Y=[h_2,\ldots,h_n]^{\mathsf T},\qquad
 D=\begin{pmatrix}P&-PX\\-Y&I\end{pmatrix}.
$$

Use $r$ tests, grouped into $n$ tests $U_i$ and $n-1$ tests $V_j$.
The $r$ rivals are indexed by the rows, in the same two groups.
For a parameter $\theta>0$, give $x$ score 1 on every test. A rival's
score is 0, 1 or $1+\theta$ according as the matrix entry is
$1,0,-1$. The rankings, including ties, are fixed throughout. With
$M_{ij}=\mathbf1_{\{D_{ij}=-1\}}$, the difference matrix is
$$
 D_\theta=D-(\theta-1)M .
$$

**Theorem 1.** Put $v_i=\sum_{a=0}^{n-i} n^a$ for $1\le i\le n-1$
and $L=n v_1+\sum_{i=1}^{n-1}v_i$. Then

$$
\begin{array}{rcl}
 0<\theta<1 &\Longrightarrow& \tau(D_\theta)\le n+1,\\
 \theta=1 &\Longrightarrow& \tau(D_\theta)=L>n^n,\\
 \theta\ge1+1/(v_1-1)&\Longrightarrow&\tau(D_\theta)=+\infty .
\end{array}
\tag{2}
$$

Each rival can be exposed against **all** other labels in at most $n-1$
slots for every $\theta>0$. Consequently the limiting closure is the
identity whenever $x$ has finite cost. In that case even the one-slot
comparisons distinguish each ordered pair, since a strict word win over
one rival requires a strict primitive win over it.

| Primitive tests | Labels | Cost for $0<\theta<1$ | Exact cost at $\theta=1$ | A sufficient increase above 1 for permanent hiding |
|---:|---:|---:|---:|---:|
| 7 | 8 | $\le5$ | 451 | $1/84$ |
| 15 | 16 | $\le9$ | 21,913,095 | $1/2{,}396{,}744$ |
| 31 | 32 | $\le17$ | 20,988,295,479,420,645,391 | $1/1{,}229{,}782{,}938{,}247{,}303{,}440$ |

### Proof of the three costs

For $\theta<1$ use every $U_i$ once and $V_1$ once. Calling these
counts $c_0$, the top block of $Dc_0$ is zero and the bottom block
is the first unit vector. Each row has a negative entry among the
chosen columns, so $Mc_0>0$. This proves the first claim.

For $\theta=1$, let $J$ have ones on its first superdiagonal and zeros
elsewhere, of size $n-1$. Orthogonality gives $YX=nJ$. Put
$K=(I-nJ)^{-1}=\sum_{a=0}^{n-2}n^a J^a$. Block elimination gives
$$
 D^{-1}=
 \begin{pmatrix}
 (I+XKY)P&XK\\
 KYP&K
 \end{pmatrix}.
 \tag{3}
$$
The inverse is integral and nonnegative. Indeed $K\ge0$. In column $j$
of $XK$ the leading term is $n^{j-1}h_1$, larger in every entry than
the sum of the magnitudes of all remaining terms. In row $i$ of $KYP$
the leading term is $n^{n-1-i}h_n^{\mathsf T} P$, again positive and
dominant. In $XKYP$ the leading term is
$n^{n-2}h_1h_n^{\mathsf T} P$, whose entries all equal $n^{n-2}$.
The remaining terms in each entry have total absolute value bounded by
$$
 n^{n-2}\sum_{a\ge1}(a+1)n^{-a}
 =n^{n-2}\big((1-1/n)^{-2}-1\big)
 \le \tfrac79 n^{n-2}.
$$
Adding $P$ leaves that block strictly positive for $n\ge4$.

Every integer word with $Dc>0$ satisfies $Dc\ge\mathbf1$, hence
$c\ge c_*:=D^{-1}\mathbf1$. This coordinatewise smallest word is
itself feasible. Write $c_*=(u,v)$ in blocks. Elimination gives
$$
 v=K(\mathbf1+n e_{n-1}),\qquad u=h_n+Xv.
$$
These are exactly the claimed $v_i$, and $\sum_i u_i=n v_1$ by
orthogonality. This proves the middle claim, including the unique
optimal **count vector**.

Finally $Mc_*\ge(v_1-1)\mathbf1$. In a top row with $h_n(i)=1$ the
$V_1$ term alone gives $v_1$. In a row with $h_n(i)=-1$, the negative
positions give $u_i+\sum_{j:h_j(i)=-1,\ j<n}v_j\ge v_1-1$ by the
formula for $u_i$. In bottom row $j$ they give
$(n v_1+v_j-1)/2$, since $Yu=v-\mathbf1$.

Thus for $\theta-1\ge1/(v_1-1)$ we have $D_\theta c_*\le0$. To see why
this rules out **all** winners, suppose $D_\theta c>0$. By (3) it
would follow that $c>(\theta-1)D^{-1}Mc\ge0$. However
$(\theta-1)D^{-1}M c_*\ge c_*$. Taking the minimum of $c_i/(c_*)_i$
contradicts these two inequalities. This proves (2).

### Exposing the rivals

Compare scores relative to $x$. A rival gains $\theta$ at each
negative entry of its row and loses one at each positive entry.

* For bottom row $j$ use the $U_i$ with $h_{j+1}(i)=1$. This row
  gains on all $n/2$ slots. No other bottom row has that same positive
  support in the Hadamard column, and a top row gains on at most one
  $U$ slot.
* For top row 1 use all $V$ tests. It alone gains on every slot.
* For top row $i>1$ put $S_i=\{j<n:h_j(i)=h_n(i)\}$. Use each $V_j$
  with $j\in S_i$ twice and $U_1$ once. The sets $S_i$ have size
  $n/2-1$ and are distinct. Equality would make two Hadamard rows
  equal up to sign. Row $i$ gains $2|S_i|\theta$. Row 1 loses one on
  $U_1$. Other top rows with index above 1 miss at least one selected
  $V$ test, and every bottom row gains at most $\theta$.

This completes the proof. $\square$

### All sizes and the sharp logarithmic order

Let $T(r)$ denote the largest finite cost with at most $r$ rivals and
at most $r$ primitive tests in $\{0,1,2\}$, restricted to systems whose
closure is the identity. Then
$$
 \boxed{\log T(r)=\tfrac12 r\log r+O(r).} \tag{4}
$$

To fill the gaps between powers of two, take several blocks $D_i$ from
Theorem 1 at $\theta=1$. Make a block lower bidiagonal difference
matrix with $D_i$ on the diagonal and all entries $-1$ in the immediately
preceding column block of each row block. Other entries are zero.
If block $i-1$ has total count $b$, block $i$ must satisfy
$D_i c_i\ge(1+b)\mathbf1$. Its coordinatewise minimum is therefore
$(1+b)D_i^{-1}\mathbf1$. In particular the final block alone costs at
least the product of the individual costs, and the recursive minima
give a winning word.

To expose a rival use its local exposing word in its own block, with
all previous blocks empty. Its gain is positive. In each subsequent
block use the same recursion to ensure all subsequent rivals score
below the candidate. The designated rival is unaffected by those
later tests. Hence this whole system still has identity closure.

Use the distinct powers of two $n_i\ge4$ in the binary expansion of
$\lfloor r/2\rfloor$, omitting 1 and 2. The number of tests and rivals
is $\sum_i(2n_i-1)\le r$. We get
$$
 \log T(r)\ge\sum_i n_i\log n_i=\tfrac12 r\log r-O(r).
$$
Indeed $\sum_i n_i=r/2+O(1)$ and $\sum_i n_i\log(r/n_i)=O(r)$ by
summing a geometric series with a linear factor over the dyadic scales.
Equation (1) gives the upper bound. This is sharp in the leading term
of the logarithm. It leaves an exponential factor undetermined in cost.

## 3. A power law at the loss of a generator

The exact transition in (2) belongs to a more general class. Its cost
is controlled by rational approximation to a single positive vector.

**Theorem 2.** Let $A,M$ be rational square matrices of equal size,
with $A$ invertible, $A^{-1}\ge0$, $M\ge0$ having no zero row,
and $B=A^{-1}M$ irreducible
with positive spectral radius $\rho$. Write $t_*=1/\rho$ and
$h=[\mathbb Q(\rho):\mathbb Q]$. For $t\ge0$,
$$
 \begin{aligned}
 \tau(A-tM)<\infty &\quad\Longleftrightarrow\quad t<t_*,\\
 \tau(A-tM)&=\Theta\!\left((t_*-t)^{-(h-1)/h}\right)
 \quad (t\uparrow t_*).
 \end{aligned} \tag{5}
$$
The constants depend on the matrices. When $h=1$ the cost is bounded
up to the transition. For $h>1$ the cost diverges.

**The shrinking region of winning frequencies.** Use the
[Perron–Frobenius theorem](https://people.math.harvard.edu/archive/118r_spring_02/lectures/Perron_Frobenius.pdf#page=1)
to take positive right and left eigenvectors $w,\ell$ of $B$ for the
simple eigenvalue $\rho$. Normalize $\mathbf1^{\mathsf T} w=1$. Since
$M$ has no zero row, $Mw>0$.

Set $R=A-t_*M$. Its right kernel is spanned by $w$, and
$\ell^{\mathsf T} A^{-1}$ is a strictly positive left nullvector.
With $\varepsilon=t_*-t>0$ we have
$(A-tM)w=\varepsilon Mw>0$. Rational approximation and clearing
denominators gives a winning word. For $t\ge t_*$ the positive left
nullvector gives a nonpositive weighted sum of the proposed margins.

For any winning frequency vector $u=c/\|c\|_1$ we have
$Ru>-\varepsilon Mu$. Since $Mu$ is bounded on the simplex and the
positive weighted sum of the entries of $Ru$ is zero, all these
entries are $O(\varepsilon)$ in absolute value. On the subspace of
vectors with coordinate sum zero, $R$ is injective and has a bounded
inverse on its image. Therefore
$$
 \|u-w\|_\infty\le C\varepsilon.
$$
Conversely every frequency vector within $c_0\varepsilon$ of $w$
wins, for a sufficiently small fixed $c_0>0$, because the margins at
$w$ are $\varepsilon Mw$. The problem is now to find the least
denominator needed to enter such a neighborhood.

**The lower bound.** Both eigenvectors may be taken over
$K=\mathbb Q(\rho)$ by linear algebra. If $h=1$, the rational
eigenvector $w$ already suffices for all $t<t_*$. Assume $h>1$ and
scale $\ell$ so that its coordinates are algebraic integers. For a
nonzero nonnegative integer vector $c$ let $N=\mathbf1^{\mathsf T} c$.
The positive algebraic integer $\ell^{\mathsf T} c$ has nonzero integer
field norm. Its real value is at most $C_1N$. For every nonidentity
embedding $\sigma:K\to\mathbb C$, the left eigenvector $\sigma(\ell)$
belongs to a different eigenvalue, so $\sigma(\ell)^{\mathsf T} w=0$.
Bounding the other factors in the norm gives
$$
 1\le C_2 N\,\|c-Nw\|_\infty^{h-1}. \tag{6}
$$
A winning word has $\|c-Nw\|_\infty\le CN\varepsilon$. This proves the
lower bound in (5).

**The upper bound.** Take a rational basis $1,\beta_1,\ldots,\beta_{h-1}$
of $K$. Express every coordinate of $w$ in this basis and clear all
coefficient denominators with one integer $b>0$. For an integer $Q\ge1$,
partition the unit cube in dimension $h-1$ into $Q^{h-1}$ equal small
cubes. Two among the $Q^{h-1}+1$ vectors of fractional parts of
$j(\beta_1,\ldots,\beta_{h-1})$, $0\le j\le Q^{h-1}$, lie in the same
cube. Their index difference gives $1\le q\le Q^{h-1}$ such that all
$q\beta_i$ are within $1/Q$ of integers.

Substitution in the expressions for $w$ gives an integer vector $c$
with $\|c-Nw\|_\infty\le C_3/Q$ for $N=bq$. For large $Q$ the vector is
nonnegative and its coordinate sum is $N$, since the discrepancy of
the sums is an integer of magnitude less than one. Equation (6) now
forces $N\ge C_4 Q^{h-1}$. Thus $c/N$ is within $C_5 Q^{-h}$ of $w$.
Taking $Q$ of order $\varepsilon^{-1/h}$ with a large enough multiplier
gives a winning word with $N\le b Q^{h-1}$. This proves (5). $\square$

The number-field estimate is a version of the classical bad
approximation of algebraic bases, discussed for example by
[Haynes and Roeder](https://arxiv.org/pdf/2006.06157#page=6).
Here the left eigenvector supplies the norm bound directly.

### The sharp threshold for Theorem 1

Apply (5) with $A=D$ and $t=\theta-1\ge0$. The matrix $D^{-1}M$ is
strictly positive. To see this, every column of $M$ has a positive
entry either in its top block or in its last row. For a $U_i$ column
use the sign of $h_n(i)$, and for a $V_j$ column use the first row.
The corresponding columns of $D^{-1}$ are strictly positive by (3).
Every row of $M$ has a positive entry too. Therefore the exact threshold
is
$$
 \theta_*=1+\frac{1}{\rho(D^{-1}M)}.
$$

This threshold is irrational. The row sums of $MD^{-1}$ are
$Mc_*\ge(v_1-1)\mathbf1$, so its spectral radius is at least $v_1-1$.
It is similar to $D^{-1}M$. If that radius were rational, it would be
an integer, being an eigenvalue of an integer matrix. Then $1+2\rho$
would be an integer eigenvalue of
$I+2D^{-1}M=D^{-1}|D|$, where absolute values are entrywise.
But $|\det D|=1$ by (3) and
$$
 |\det |D||=n(n-1)-1
$$
by eliminating the top identity block of $|D|$, whose off-diagonal
blocks are all ones. An integer eigenvalue must divide this nonzero
determinant. This is impossible since $1+2(v_1-1)>n(n-1)-1$.

Consequently, **for each fixed $n$** the cost diverges as
$\theta\uparrow\theta_*$ before the candidate disappears from the
minimal generator. Throughout that approach the primitive rankings
and the limiting identity closure stay fixed.

## 4. One unresolved dependency for each algebraic degree

Here is a smaller family where the entire evolution of the closure
after a short prefix is explicit. Fix $h\ge2$. Make $h$ successive
layers arranged cyclically, one with two vertices and all others with
one vertex. The directed graph has every possible edge from a layer to
the next and no others. Let $M$ be its adjacency matrix. There are
$h+1$ vertices. Use one test and one rival per vertex, plus the candidate.
The candidate scores 1 everywhere, and rival $i$ scores

* 0 on its own test,
* $1+t$ on all tests in the next layer,
* 1 elsewhere.

For $t>0$ all primitive rankings are fixed. The difference matrix is
$I-tM$. The graph is strongly connected, and its positive eigenvector
is constant on each layer. Going around the cycle in the eigenvector
equations gives $\rho^h=2$, the product of the layer sizes. The degree
is $h$ by Eisenstein's criterion at 2. Therefore
$$
 t_*=2^{-1/h},\qquad
 \tau(I-tM)=\Theta\left((2^{-1/h}-t)^{-(h-1)/h}\right)
 \quad (t\uparrow t_*).
$$

Write $Y$ for the set of all rivals. For every $0<t<1$ and
$N\ge 2h(h+1)$, the prefix closure on the labels is exactly one of the
following two convex geometries.

1. If $N<\tau(I-tM)$, the only change to a set is that $Y$ also
   generates $x$. Thus $(Y,x)$ is its only rooted circuit.
2. If $N\ge\tau(I-tM)$, every subset is closed.

Indeed every rival can be exposed globally with at most five slots.
Use every next-layer test twice. If the rival has a twin in its own
layer, also use the twin's test once. The twin loses one there, and
every rival in another layer gains on at most that one extra slot.

It remains to expose $x$ against each proper subset of $Y$. It suffices
to omit just one rival. If one of the twins is omitted, assign zero to
its coordinate and one to every other coordinate. Each remaining row
wins for $x$ because $t<1$. If a singleton layer is omitted, the
surviving graph is acyclic. Give the omitted coordinate zero and assign
each remaining count to be one plus the sum of the counts of its
out-neighbors, working backwards. These integers count directed paths
starting there, including the path of length zero. Each path traverses
at most $h-1$ remaining layers and has at most two possibilities at any
fixed length, since only one layer branches. Hence each count is at most
$2h$, proving the prefix bound.

So a prefix can exhibit a perfectly valid convex geometry with a unique
minimal generating set for an arbitrarily long time. Its one circuit can
still vanish later. At $t=t_*$ that same circuit survives every degree.
This concerns which points are hidden. Numerical score tables at distinct
parameters can already differ on single tests.

### Four labels and the exact sequence of costs

For $h=2$ the score table is small enough to inspect directly.

| Alternative | Test 1 | Test 2 | Test 3 |
|---|---:|---:|---:|
| $x$ | 1 | 1 | 1 |
| $y_1$ | 0 | 1 | $1+t$ |
| $y_2$ | 1 | 0 | $1+t$ |
| $y_3$ | $1+t$ | $1+t$ | 0 |

For $0<t<1$ the preceding description of the prefix closure holds
already for $N\ge3$. To expose $y_1$ use test 3 twice and test 2 once,
and reverse the twin labels to expose $y_2$. Test 1 exposes $y_3$.
Against any two rivals, the two tests with their indices expose $x$.

Against all three, the optimal counts must have the form $(a,a,b)$.
Indeed lowering the larger of the first two counts to the smaller
preserves both twin inequalities and can only help against $y_3$.
The constraints are precisely
$$
 a>tb,\qquad b>2ta,\qquad\text{equivalently}\qquad
 2t<b/a<1/t .
$$
Both counts have to be positive. For $t\ge1/\sqrt2$ the interval is
empty. Below that threshold define integers by
$$
 b_k+a_k\sqrt2=(1+\sqrt2)^k,\qquad
 t_k=\min\left(\frac{a_k}{b_k},\frac{b_k}{2a_k}\right),\quad
 k\ge1,\qquad t_0=0.
$$
The exact first exposure is
$$
 \boxed{\tau=2a_k+b_k=b_{k+1}\quad\text{if }t_{k-1}\le t<t_k.}
$$
The first optimal vector is $(1,1,1)$ until $t_1=1/2$. At $t_k$
the interval endpoints are $b_k/a_k$ and $2a_k/b_k$, in some order.
The two numerator-denominator columns $(b_k,a_k)$ and $(2a_k,b_k)$
have determinant $b_k^2-2a_k^2=(-1)^k$. Every integer column of a
ratio strictly between them is therefore a **positive integer**
combination of the two. The cheapest such column is their sum, namely
$(b_{k+1},a_{k+1})$. It stays cheapest until the shrinking interval
excludes it at $t_{k+1}$. This proves the formula by induction, and
the thresholds tend to $1/\sqrt2$ by the displayed powers.

| $t$ | Optimal counts | First degree excluding $x$ from the closure of the rivals |
|---:|---:|---:|
| $1/2$ | $(2,2,3)$ | 7 |
| $2/3$ | $(5,5,7)$ | 17 |
| $7/10$ | $(12,12,17)$ | 41 |
| $0.707$ | $(70,70,99)$ | 239 |
| $0.7071$ | $(169,169,239)$ | 577 |
| $1/\sqrt2$ | None | Never |

For instance at $t=0.7071$ every prefix closure from degree 3 through
576 has exactly the same single circuit. Beginning at 577 every subset
is closed. All the limiting geometries for $0<t<1/\sqrt2$ are identical.

## 5. The missing direction can change the exponent

At the four-label transition above the cost has order
$\varepsilon^{-1/2}$, where $\varepsilon=1/\sqrt2-t$.
Replace just the second twin's row by $(2,0,1)$, leaving the other
three rows of the score table unchanged. The inequalities for the
candidate now read
$$
 c_1>tc_3,\qquad c_2>c_1,\qquad c_3>t(c_1+c_2).
$$
The threshold is still $1/\sqrt2$. But the first degree now has order
$\varepsilon^{-1}$. Indeed
$$
 c_1>t^2(2c_1+1)
$$
by integrality. Conversely take $c_2=c_1+1$ and
$c_3=\lfloor t(2c_1+1)\rfloor+1$. It suffices to take
$c_1>(t^2+t)/(1-2t^2)$. The three rivals are each exposed by one
coordinate for $0<t<1$. Omitting any one rival permits an immediate
strict win for $x$ against the remaining pair, for example with
$(0,1,2)$, $(1,0,1)$ or $(1,2,0)$ according to the omitted inequality.
Thus both systems have the same limiting closures on either side of
the same threshold, and the same single circuit at the threshold.

There is a geometric criterion distinguishing these exponents. It
uses the smallest subspace defined over the rationals containing the
limiting count vector. The extra strict constraint $c_2>c_1$ forbids
that entire subspace in the modified example.

**Theorem 3.** Let $D(t)=A-tM$ be a square rational matrix pencil
of size $r$, meaning $A,M$ have rational entries. Assume
$R=D(t_*)$ has rank $r-1$ with strictly positive right and left
nullvectors $w,\ell$ and $\ell^{\mathsf T}Mw>0$. Normalize $w$ to have
coordinate sum one. Let $h$ be the algebraic degree of $t_*$, and let
$W$ be the smallest rationally defined real subspace containing $w$.
Write $\varepsilon=t_*-t$. Then $\tau(R)=\infty$, and as
$\varepsilon\downarrow0$,
$$
 \boxed{
 \tau(D(t))=
 \begin{cases}
 \Theta(\varepsilon^{-(h-1)/h}),&
       MW\cap\mathbb R_{>0}^r\ne\varnothing,\\[2pt]
 \Theta(\varepsilon^{-1}),&
       MW\cap\mathbb R_{>0}^r=\varnothing .
 \end{cases}}
 \tag{7}
$$

No sign condition on $A^{-1}$ or $M$ is needed. In the first
four-label example $W=\{(a,a,b)\}$ and $Mw>0$. In the modified example
one row of $M$ is zero and $MW$ misses the positive orthant. The left
nullvector for the displayed order of modified inequalities is
$(2,1,\sqrt2)$.

### Geometry of the limiting ray

The parameter $t_*$ is algebraic. The determinant polynomial has a
simple zero there since the adjugate of $R$ is a nonzero multiple of
$w\ell^{\mathsf T}$ and $\ell^{\mathsf T}Mw\ne0$. Choose the nullvectors
over $K=\mathbb Q(t_*)$. As in Section 3, every winning frequency $u$
satisfies $\|u-w\|_\infty=O(\varepsilon)$, using $Ru>-\varepsilon Mu$,
the boundedness of $Mu$ and the positive left nullvector. This same
argument with $|\varepsilon|$ also rules out wins just above $t_*$,
since then $\varepsilon\ell^{\mathsf T}Mu<0$. At $t_*$ the left
nullvector forbids a win directly.

Use the $h$ embeddings $\sigma:K\to\mathbb C$, including the given real
embedding. Write $w_\sigma=\sigma(w)$ and $\ell_\sigma=\sigma(\ell)$.
For distinct embeddings $\sigma,\gamma$,
$$
 \ell_\sigma^{\mathsf T}M w_\gamma=0,
 \qquad
 \ell_\sigma^{\mathsf T}M w_\sigma\ne0 .
 \tag{8}
$$
Indeed the left and right equations for $A$ give two different
multipliers $\sigma(t_*)$ and $\gamma(t_*)$ on the same scalar.
The diagonal term is a conjugate of a nonzero number. The $w_\sigma$
therefore form an independent family. Every rational equation
satisfied by $w$ holds for every $w_\sigma$, so they belong to the
complexification of $W$. Conversely expanding $w$ in a rational basis
of $K$ puts it in the span of at most $h$ rational vectors. Thus
$\dim W=h$ and the $w_\sigma$ span its complexification. In particular,
$$
 AW\subseteq MW,\qquad
 \dim MW=h,\qquad RW=MW\cap\ker\ell^{\mathsf T}.
 \tag{9}
$$
For the first two statements use the eigenvector equations and (8).
For the third, both sides have dimension $h-1$ and the inclusion holds.

### When an integer count must leave the subspace

If $MW$ contains no strictly positive vector, (9) makes winning
impossible anywhere in $W$, for any $t$. Take a fixed finite system of
integer linear equations defining $W$. An integer count vector $c$
outside it violates at least one by magnitude at least one. But for
a win each violation is $O(\varepsilon\|c\|_1)$ by the frequency bound.
This proves the second lower bound in (7).

For an upper bound valid in either case, choose any $p>0$ scaled to
$\ell^{\mathsf T}p=\ell^{\mathsf T}Mw$. Solve $Rv=p-Mw$ using
$\operatorname{im} R=\ker\ell^{\mathsf T}$. Then
$$
 D(t)(w+\varepsilon v)=\varepsilon(p+\varepsilon Mv).
 \tag{10}
$$
Multiplying by a large constant times $\varepsilon^{-1}$ and rounding
to integers preserves the strict margins and positivity for all small
$\varepsilon$. This gives the second upper bound.

### When the subspace contains a winning direction

If $MW$ contains a strictly positive vector, choose $p$ there with the
same scaling as above. Equation (9) permits $v\in W$ in (10).
For the lower bound in (7), scale $\ell$ so $\ell^{\mathsf T}M$
has algebraic integer entries. For a winning count $c$ near the
transition, $\ell^{\mathsf T}Mc$ is positive by the frequency bound.
Use its field norm as in (6), applying (8) to the conjugates, to get
$1\le CN\|c-Nw\|_\infty^{h-1}$ with $N=\|c\|_1$. This gives the first
lower bound.

It remains to approximate the **moving** target in (10). We give the
lattice argument since approximating $w$ alone need not give a win.

On $W$ take coordinates
$z_\sigma(c)=\ell_\sigma^{\mathsf T}M c$, using one complex coordinate
for each conjugate pair. By (8) this is a real-linear isomorphism into
a real space of dimension $h$, counting a complex coordinate twice.
The image of $W\cap\mathbb Z^r$ is a full lattice because $W$ is
rationally defined. For every nonzero lattice point the product of
the absolute values of these coordinates, counting complex pairs twice,
is at least one. It is the absolute field norm of a nonzero algebraic
integer. Nonvanishing follows from (8), since if the principal
coordinate vanished all its conjugates would vanish.

For $Q\ge1$, scale the principal real coordinate by $Q^{1-h}$ and
every other real dimension by $Q$. Covolume is unchanged, and the
product bound still holds, giving shortest nonzero length at least
one. The scaled lattices have a common bound on their covering radii.
Indeed a Voronoi cell about zero has fixed volume, is convex and contains
the ball of radius $1/2$. A point at distance $R_0$ in that cell spans
with the central perpendicular disk of radius $1/2$ a cone of volume
a fixed positive constant times $R_0$. This bounds $R_0$ uniformly.
In dimension one this is just the interval length bound.

Set $Q=\varepsilon^{-1/h}$ and approximate
$C_0 Q^{h-1}(w+\varepsilon v)$ in the scaled coordinates by a lattice
point. On returning to the original coordinates the error has the form
$$
 a w+e,\qquad |a|\le C_1 Q^{h-1},\qquad \|e\|_\infty\le C_2/Q,
$$
by (8), with constants independent of $C_0$. Its effect after applying
$D(t)$ is $O(1/Q)$ since $D(t)w=\varepsilon Mw$. By (10) the target
has margins $C_0(p+\varepsilon Mv)/Q$. Choosing $C_0$ sufficiently
large therefore gives a positive integer count vector with strict wins
and cost $O(Q^{h-1})$. This finishes (7). $\square$
