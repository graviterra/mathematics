# How long does a single rooted circuit survive?

**Graviterra** · Independent composition

[Copy costs](GEOMETRY-COST.md) · [Convex geometries](THEOREM.md) · [Two tests](DEEP-TWO-SCORES.md)

Let a candidate's score rise by the same amount $\varepsilon$ in
every primitive test, leaving every rival fixed. Suppose its initial
score is exactly the mean of the rival scores in each test. A rooted
circuit that persists forever at $\varepsilon=0$ can survive a long
time at small positive $\varepsilon$.

* With $h$ tests and $s+1$ rivals, $1\le s<h$, the logarithmic growth
  exponent of this lifetime is **$s/h$ for almost every table** in the
  centered model below, using Lebesgue measure on the entries of $B$. A condition on integer linear combinations of
  test columns gives the stronger two-sided estimate
  $\Theta(\varepsilon^{-s/h})$.
* **Any finite list of rational exponents in $(0,1)$** can occur with
  the same labeled alternatives, the same tests, and the same strict
  ranking in each test. Each exponent is achieved by a different
  algebraic calibration. The prefix closures differ only in the time
  at which the very same circuit disappears.
* Even with **two tests and three labels**, the logarithmic growth
  exponent can fail to exist. Its lower and upper limits can be 0 and 1.

The second result uses extra test columns when needed. The dimensions
and rankings can be fixed across a prescribed finite list. No claim is
made about one fixed size handling every rational exponent.

These are written proofs for exact additive scores. The numerical tables
are observable and may differ already in degree one. The object compared
here is the closure on labeled alternatives at each prefix.

## 1. A whole prefix described by one integer

Take a real $s\times h$ matrix $B$. Define
$$
 D=\begin{pmatrix} B\\ -\mathbf1^{\mathsf T} B\end{pmatrix}.
$$
In primitive test $j$, candidate $x$ scores $\varepsilon$ and rival
$y_i$ scores $-D_{ij}$. The rival scores sum to zero. Impose these open
conditions on the table.

1. Every column of $D$ has one negative entry and all its remaining
   entries are positive and pairwise distinct.
2. Each of the $s+1$ rows is the negative entry in some column.

For $0\le\varepsilon<\min_j\max_i(-D_{ij})$ every primitive ranking is strict and
unchanged. The candidate ranks second on every test. Write
$Y=\{y_1,\ldots,y_{s+1}\}$. Tests concatenate by addition, and a family
reports the maximum total score among its members. The closure $C_L(S)$
consists of labels whose addition to $S$ leaves every reported maximum
unchanged for all words of lengths 1 through $L$. Set
$C_L(\varnothing)=\varnothing$.

A word with integer counts $c\ge0$ and length $N=\mathbf1^{\mathsf T}c>0$
exposes $x$ against $Y$ precisely when
$$
 Dc>-\varepsilon N\mathbf1.
 \tag{1}
$$
Let $\tau(\varepsilon)$ be the minimum such length, or $\infty$ if
none exists. For **every** $L\ge1$,
$$
 C_L(S)=
 \begin{cases}
 Y\cup\{x\},& S=Y\ \text{and}\ L<\tau(\varepsilon),\\
 S,& \text{otherwise}.
 \end{cases}
 \tag{2}
$$
Each rival wins a primitive test against all other labels. If that
rival is omitted, $x$ wins the very same test against all remaining
rivals. This proves (2). Both closures are convex geometries, one
having only the rooted circuit $(Y,x)$ and the other having none.
At zero the sum of the margins in (1) forbids a win.

The matrix $B$ has rank $s$ and admits $w>0$ with $Bw=0$ and
$\mathbf1^{\mathsf T}w=1$. To verify this, choose one column for each
rival and order these $s+1$ columns so the negatives are on the diagonal.
The resulting square submatrix $D_0$ of $D$ has column sums zero. Take
$a>0$ small enough that $P=I+aD_0$ has strictly positive entries.
It is column stochastic. An accumulation point of the Cesàro averages
of the iterates of a probability vector under $P$ is fixed by $P$,
hence strictly positive and killed by $D_0$. The top left $s\times s$
minor of $D_0$ is invertible by strict column diagonal dominance,
since the omitted last entry in each of these columns is positive.
This proves the rank claim. Assign small positive weights to all extra
columns and correct the first $s$ weights by that invertible minor.
The weights stay positive and can be normalized.

In particular every $\varepsilon>0$ admits a winning integer word by
rational approximation to $w$. Moreover $\tau$ stays bounded as
$\varepsilon\downarrow0$ **if and only if** $\ker B$ contains a
nonzero nonnegative integer vector. For necessity, a bounded collection
of lengths gives finitely many count vectors, so some vector must
succeed arbitrarily near zero. Then $Dc\ge0$, forcing $Dc=0$.
Sufficiency follows from (1).

## 2. Codimension and the generic exponent

The critical frequencies $u\ge0$, $\sum_j u_j=1$, $Bu=0$ have
codimension $s$ in the frequency simplex. They can form a
positive-dimensional set. There is no need for an isolated critical
ray as in the square pencils in
[the copy-cost theorem](GEOMETRY-COST.md#5-the-missing-direction-can-change-the-exponent).

**Theorem 1.** Put $\kappa=(h-s)/s$. If for some $b>0$
$$
 \|Bz\|_\infty\ge b\|z\|_\infty^{-\kappa}
 \qquad(0\ne z\in\mathbb Z^h),
 \tag{3}
$$
then
$$
 \boxed{\tau(\varepsilon)=\Theta(\varepsilon^{-s/h}).}
 \tag{4}
$$
For Lebesgue almost every $B$ in the open region of Section 1,
including in each nonempty region of fixed strict rankings,
$$
 \boxed{\lim_{\varepsilon\downarrow0}
 \frac{\log\tau(\varepsilon)}{\log(1/\varepsilon)}=\frac{s}{h}.}
 \tag{5}
$$
The measure in this statement is on the $sh$ independent entries of
$B$. The almost-everywhere conclusion concerns the logarithm and does
not assert (3).

**Proof.** We use a slightly weaker hypothesis allowing a loss
$\delta\ge0$ in the exponent of (3),
$$
 \|Bz\|_\infty\ge b_\delta\|z\|_\infty^{-\kappa-\delta}
 \qquad(0\ne z\in\mathbb Z^h).
 \tag{6}
$$
Since the entries of $Dc$ sum to zero, a win in (1) requires
$\|Bc\|_\infty\le s\varepsilon N$. Thus
$$
 N\ \ge\ (b_\delta/(s\varepsilon))^{1/(1+\kappa+\delta)}.
 \tag{7}
$$

For an upper bound complete the rows of $B$ to an invertible real
$h\times h$ matrix $E$. Write $Q=\varepsilon^{-1/h}\ge1$ and
$$
 S_Q=\operatorname{diag}(Q^{h-s}I_s,Q^{-s}I_{h-s}).
$$
The lattice $S_Q E\mathbb Z^h$ has fixed covolume. Every nonzero
vector in it has Euclidean length at least $c_\delta Q^{-s\delta}$
for a constant $c_\delta>0$. Indeed if $\|S_QEz\|_2<1$, then
$\|z\|_\infty=O(Q^s)$ by inverting the map. Equation (6) gives
$$
 Q^{h-s}\|Bz\|_\infty\ \ge\ c_\delta Q^{-s\delta}.
$$
Decrease $c_\delta$ to at most one to cover the other case.

Consequently the covering radius is at most
$R_Q=C_\delta Q^{s\delta(h-1)}$. To see this, the Voronoi cell around
zero contains a ball of radius $c_\delta Q^{-s\delta}/2$. For any
nonzero point of the cell take the central disk of that ball perpendicular
to the point's radius vector. By convexity the cone from the point to
that disk lies in the cell. Its volume is a constant
times the distance of the point from zero times $Q^{-s\delta(h-1)}$.
The cell's fixed volume gives the asserted bound.

For a constant $A>0$, approximate $S_Q E(A R_Q Q^s w)$ within $R_Q$
by $S_Q E c$ for $c\in\mathbb Z^h$. On returning to the original
coordinates this gives
$$
 \|c-A R_Q Q^s w\|_\infty\le C R_Q Q^s,\qquad
 \|Bc\|_\infty\le R_Q Q^{s-h},
$$
where $C$ is independent of $A,Q$ and the second inequality uses $Bw=0$.
Choose $A$ large enough that $c>0$ and
$N=\mathbf1^{\mathsf T}c\ge(s+1)R_Q Q^s$, using $w>0$.
Since $\|Dc\|_\infty\le s\|Bc\|_\infty<\varepsilon N$, we have a win.
Thus
$$
 \tau(\varepsilon)=O_\delta(Q^{s+s\delta(h-1)}).
 \tag{8}
$$
With $\delta=0$, (7) and (8) prove (4).

To obtain (5), fix $\delta>0$ and restrict the entries of $B$ to a
bounded box. For an integer $z$ of sup norm $n\ge1$, the volume where
$\|Bz\|_\infty<n^{-\kappa-\delta}$ is at most
$C n^{-s(1+\kappa+\delta)}$. In each row, fix all entries except one
multiplying a coordinate of absolute value $n$. Its admissible values
lie in an interval of length at most $2n^{-1-\kappa-\delta}$.
There are $O(n^{h-1})$ possible $z$ on that shell. The total is summable
because $s(1+\kappa)=h$. Hence almost every matrix violates this bound
only finitely many times. Excluding the null set where some nonzero
integer vector lies in the kernel, the finitely many exceptions can be
absorbed into $b_\delta>0$ in (6). Take countably many boxes and
$\delta=1/k$ for positive integers $k$. The lower and upper exponents
from (7) and (8) both tend to $s/h$ as $\delta\downarrow0$. $\square$

## 3. Realizing prescribed exponents with unchanged rankings

**Theorem 2.** In every nonempty open region of Section 1 with specified
primitive rankings there is an algebraic matrix $B$ satisfying (3).
Furthermore, given any finite nonempty list of rational numbers in
$(0,1)$, one can choose a common number of rivals, a common number of
tests and a single strict ranking on each test so that each prescribed
$\alpha$ occurs as
$$
 \tau(\varepsilon)=\Theta(\varepsilon^{-\alpha})
$$
for some algebraic table with these rankings. In every table the only
parameter change is the common increase $\varepsilon$ of the candidate.

**Proof.** We use a classical source of admissible lattices, the
embeddings of a totally real field, as in
[Skriganov's introduction](https://www.mathnet.ru/links/618b4666581a11109f9ae009b467cb08/aa459.pdf#page=1).
The argument below includes the product bound and the choice of a basis
to fit the requested rankings.

Take a root $\theta$ of
$$
 f(X)=\prod_{i=1}^h(X-10i)-2.
$$
This polynomial is Eisenstein at 2 since $h\ge2$. Its $h$ roots are
real and distinct, one in each interval $(10i-1,10i+1)$ by the signs
at the endpoints. Let $\sigma_i$ be the $h$ real embeddings of
$\mathbb Q(\theta)$, and set $V_{ij}=\sigma_i(\theta^{j-1})$. The
Vandermonde matrix $V$ is invertible. Start with any table $B_0$ of
the desired rankings and complete it by extra rows to an invertible
matrix $E_0$. Approximate $V^{-1}E_0$ arbitrarily closely by a rational
invertible matrix. Multiplying it by $V$ on the left achieves the same
strict rankings on the first $s$ rows and the associated last row of
$D$. Clearing denominators of the rational matrix by one positive
factor preserves these rankings. This gives $E=VT$ for an invertible
integral matrix $T$, with $B$ the first $s$ rows of $E$.

For $0\ne z\in\mathbb Z^h$, the coordinates of $Ez$ are the conjugates
of the nonzero algebraic integer $\sum_j(Tz)_j\theta^{j-1}$. The product
of their absolute values is at least one. Indeed their product before
taking absolute values is the nonzero integer determinant of
multiplication by this element on $\mathbb Z[\theta]$. Therefore
$$
 1\le \|Bz\|_\infty^s (C\|z\|_\infty)^{h-s}.
$$
This is (3).

In fact these examples are dense. Divide the resulting $B$ by the
positive integer used to clear denominators. The inequality survives
with a smaller constant and the matrix is as close as desired to $B_0$.
Matrices with bounded cost are also dense, since rational matrices in
this open region have positive rational kernel vectors by the argument
in Section 1 and rational approximation within the kernel. Thus even
arbitrarily tight open bounds on the starting entries leave both kinds
of lifetime possible.

Now write the prescribed numbers as $\alpha_i=a_i/b_i$ in lowest
terms. Let $s$ be the least common multiple of the numerators and
$h_i=s/\alpha_i$. These are integers with $h_i>s$. In each table
assign the first $s+1$ columns to distinct winning rivals, with any
fixed strict order of the other rivals below the candidate. Let every
remaining column have the same ranking as column one. Such a table
exists by choosing the positive entries distinct in the desired order
and setting the one negative entry to minus their sum. Apply the first
part of the proof separately with $h=h_i$.

Complete each table to $H=\max_i h_i$ columns with copies of its first
column. This preserves the cost exactly, since the counts of the copies
can be merged into the count of the first test. If distinct numerical
tests are desired, instead multiply the rival scores in the added
columns by distinct positive integers $m_j>1$, keeping $x$ at
$\varepsilon$. The new tests can avoid all coincidences. The upper
bound still uses only the old tests. For the lower bound, merge the
new counts into the first count with coefficients $m_j$. The resulting
vector $z$ has sup norm at most $(\max_j m_j)N$ and any win still
requires $\|Bz\|_\infty\le s\varepsilon N$, so (3) gives the original
power law. The original columns were already distinct since (3)
excludes $B(e_i-e_j)=0$. $\square$

For example two rivals and three tests suffice to compare the exponents
$1/2$ and $1/3$. Take $s=1$ and either
$$
 B=(-1,\sqrt2,\ 2\sqrt2)
 \qquad\text{or}\qquad
 B=(-1,\theta,\theta^2),
$$
where $\theta$ is the largest root of the cubic above. The first uses a
quadratic basis and a scaled copy of the second column. The second uses
a cubic basis. Both have the same strict rankings and exactly the
closures in (2). In the first table the count of the third test merges
into the second with coefficient two. The same product bound and
Theorem 1 on the two original tests give the claimed square-root rate.

## 4. With three labels even the logarithmic exponent can fail

Take $0<\lambda<1$ irrational and the two tests
$$
\begin{array}{c|cc}
 &1&2\\\hline
 x&\varepsilon&\varepsilon\\
 y_1&\lambda-1&\lambda\\
 y_2&1-\lambda&-\lambda .
\end{array}
$$
For $0\le\varepsilon<\min(\lambda,1-\lambda)$ these satisfy Section 1.
At a proportion $a/n$ of uses of the first test the rivals' scores per
slot are $\lambda-a/n$ and its negative. Consequently
$$
 e_n=\min_{a\in\mathbb Z}|\lambda-a/n|,\qquad
 \tau(\varepsilon)=\min\{n\ge1:e_n<\varepsilon\}.
$$
A nearest numerator lies between 0 and $n$. This is the smallest
denominator in a shrinking open interval. For the related question of
distributions with moving centers see
[Marklof, *Smallest denominators*](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/blms.13034).
Here the center stays fixed.

**Theorem 3.** For the irrationality exponent
$\mu=\sup\{\eta:e_n<n^{-\eta}\text{ for infinitely many }n\}$,
with $1/\infty=0$, one has
$$
 \boxed{
 \liminf_{\varepsilon\downarrow0}
 \frac{\log\tau(\varepsilon)}{\log(1/\varepsilon)}=\frac1\mu,
 \qquad
 \limsup_{\varepsilon\downarrow0}
 \frac{\log\tau(\varepsilon)}{\log(1/\varepsilon)}=1-\frac1\mu.}
$$
Moreover $\tau(\varepsilon)=\Theta(\varepsilon^{-1/2})$ if and only if
$\inf_{n\ge1} n^2e_n>0$.

**Proof.** For every integer $Q\ge1$, two of the $Q+1$ fractional
parts of $j\lambda$, $0\le j\le Q$, lie in the same one of $Q$ equal
subintervals of $[0,1)$. Their index difference $1\le q\le Q$ gives
$e_q<1/(qQ)$. Such $q$ tend to infinity with $Q$ by irrationality,
so $\mu\ge2$.

If $\mu<\infty$, take $\eta>\mu$. Then $e_n\ge n^{-\eta}$ eventually,
giving $\tau(\varepsilon)>\varepsilon^{-1/\eta}$ for small
$\varepsilon$. Also the preceding $q$ must satisfy
$q>Q^{1/(\eta-1)}$ for large $Q$, hence $e_q<Q^{-\eta/(\eta-1)}$.
Taking $Q=\lceil\varepsilon^{-(\eta-1)/\eta}\rceil$ gives the upper
bound on the limsup as $\eta\downarrow\mu$. For $\mu=\infty$ the
bounds 0 and 1 in these directions follow by rounding the numerator
at $n=\lceil1/\varepsilon\rceil$.

Conversely take $1<\eta<\mu$ and arbitrarily large $n$ with
$e_n<n^{-\eta}$. At $\varepsilon=2e_n$, one has $\tau\le n$, giving
a liminf at most $1/\eta$. At $\varepsilon=e_n$, the nearest fraction
$a/n$ is **excluded** by the strict inequality. Every better fraction
$b/q$ then satisfies
$$
 \frac1{nq}\le\left|\frac bq-\frac an\right|<2e_n .
$$
Thus $\tau(e_n)>1/(2ne_n)$, giving a limsup at least $1-1/\eta$.
Let $\eta$ increase to $\mu$.

Finally, $e_n\ge c/n^2$ gives the square-root lower bound and forces
the pigeonhole denominator $q>cQ$, proving the upper bound as well.
Conversely, apply the square-root lower bound at $2e_n$ and use
$\tau(2e_n)\le n$ to get a positive lower bound on $n^2e_n$ for all
large $n$. The finitely many other values are positive. $\square$

For $\lambda=\sqrt2-1$, the integer estimate
$|(a/n+1)^2-2|\ge1/n^2$ at a nearest numerator implies the square-root
law. For $\lambda=\sum_{k\ge1}10^{-k!}$ the decimal has unbounded gaps
between successive ones and is irrational. Truncating after $k$ terms
gives error at most $2\cdot10^{-(k+1)!}$ at denominator $10^{k!}$,
hence $\mu=\infty$. The logarithmic limits are then 0 and 1 even
though the primitive rankings and the two possible prefix closures
are exactly the same as in the quadratic example.
