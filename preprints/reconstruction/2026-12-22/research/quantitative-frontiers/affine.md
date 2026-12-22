# One rival below the projective count

**Graviterra** · Quantitative convex geometry

Removing one rival from the projective row count leads to a second exact extremum. At the smallest possible number of probes the extremizers are affine spaces. The proof connects an optimal affine cover to projective covers of one lower dimension by conditioning at a single probe.

## 1. The two adjacent thresholds

Use the score losses and the weighted covering criterion of [the projective theorem](projective.md). The root competes against at most $m$ rivals whose score differences have row range at most one. A word's score is divided by its length. The loss compares the best continuous margin with the best integer-word margin.

Let $q\ge N\ge2$ be integers and put
$$
 P_j=1+q+\cdots+q^j,\qquad
 d_0=q^N,\quad B=P_{N-1},\quad C=P_{N-2},\quad m_0=qB=P_N-1.
$$

**Theorem.** With at most $m_0$ rivals the loss, even against words of exactly $N$ slots, is at most $1-1/q$. Equality requires $d\ge d_0$ and all $m_0$ rivals. At $d=d_0$, equality holds precisely for the points and hyperplanes of an affine space of dimension $N$ and order $q$, up to relabelling and a common additive constant in the rival-minus-root matrix. The optimal continuous frequency is then uniquely uniform.

For $N=2$ this permits arbitrary affine planes of order $q$. For $N\ge3$ an affine space of this dimension and order exists exactly when $q$ is a prime power. Whenever the space exists, equality can occur for the cumulative loss at every $d\ge d_0$, with only the full rival set generating the root at budget $N$ and all labels exposed at $N+1$.

Consequently at prime powers $q\ge N$ and $d\ge P_N$ the two consecutive row counts have the following values.

| Rival limit | Largest loss | Fewest probes attaining it | Geometry forced at that probe count |
|---|---:|---:|---|
| $P_N-1$ | $1-1/q$ | $q^N$ | affine |
| $P_N$ | $q^N/P_N$ | $P_N$ | projective |

The loss increases by exactly $1/(qP_N)$. For three copies and $q=3$, 39 rivals can hide a margin of $2/3$ on 27 probes. The fortieth allows $27/40$, and attaining that larger loss requires 40 probes.

## 2. Deleting a point strengthens the integer count

Suppose the loss is at least $1-1/q$. By [the high-loss reduction](projective.md#1-a-covering-criterion-for-real-scores) there is a weighted $N$-cover on the positive coordinates of an optimal frequency $w$, of load at most $1/q$. At any strictly smaller load, the nested integer count already requires at least $P_N$ blocks. This proves the upper bound.

The ordinary ceiling recursion at load exactly $1/q$ would only force $q^N$ blocks. A stronger bound follows by conditioning. For a positive-weight point $x$, restrict to blocks through $x$, delete $x$ and renormalize the remaining weights. This is an $(N-1)$-cover with load at most
$$
                    \frac{1/q-w_x}{1-w_x}<1/q.
 \tag{1}
$$
Thus the nested count on it forces at least $P_{N-1}=B$ blocks through $x$ and at least $C$ common blocks through $x,y$ for every other point $y$. For $N=2$ the latter bound is simply one. Since average weighted degree is at most $m_0/q=B$, there are exactly $m_0$ blocks, every point has degree $B$ and all blocks have mass $1/q$.

Counting weights in the blocks through $x$ gives
$$
 \frac Bq\ge B w_x+C(1-w_x),\qquad
 w_x\le\frac{B/q-C}{B-C}=\frac1{q^N}.
$$
This proves the probe lower bound. At $d=d_0$ every optimal frequency is uniform and every pair has exactly $C$ common blocks. Every block has $q^{N-1}$ points.

**Actual scores at the threshold.** The argument so far proves only incidence. In the notation of the projective covering criterion, when $q>N$ equality in its inequality (3) immediately gives $b_i=\mathbf1_{S_i}$ on the support and zero row slack. For $q=N$ the denominator requires extra care. Each nonempty block has $u_i=b_i\cdot w>0$, and from that same calculation
$$
 \frac1N=w(S_i)\le\frac{u_i}{N(u_i+s_i)}\le\frac1N .
$$
Thus $s_i=0$. All entries on $S_i$ have to equal $Nu_i$ and all off the block are zero. Every block has a private $N$-list since otherwise deletion contradicts the bound $m\ge m_0$ just proved. On its private list only this row can satisfy the blocking inequality. It must obey $Nu_i\ge1-1/N+u_i$, forcing $Nu_i=1$. Thus in both cases the normalized entries are binary on the support. Since all row means coincide and every row is tight at $w$, the additive constant is common to all rows.

## 3. From local projective spaces to affine space

Assume $d=d_0$. If $N=2$, there are $q^2$ points, lines of size $q$ and every pair is on exactly one line. This is an affine plane. For each point outside a line, exactly $q$ of its $q+1$ lines meet the given line, giving a unique parallel.

Now let $N\ge3$. Fix a point $x$. After deleting it, the $B$ blocks through $x$ cover every $N-1$ remaining points. By uniformity their load equals
$$
               \frac{q^{N-1}-1}{q^N-1}=\frac CB.
$$
This is exactly the projective threshold in dimension $N-1$.

To apply the [projective equality classification](projective.md#3-projective-equality-is-forced), give each of these blocks its indicator as a row. Every $(N-1)$-word has maximum one and the uniform distribution on the remaining points gives maximum $C/B$. The projective upper bound makes this uniform distribution an optimum. The projective theorem therefore applies to **all** these points, including any duplicate columns. Hence the remaining points fall into $B$ classes of $q-1$ points, with incidence of the classes and blocks forming the points and hyperplanes of a projective space of dimension $N-1$ and order $q$.

For a set of original points let its span be the intersection of all blocks containing it, with the empty intersection equal to the whole point set. For sets containing $x$ this span consists of $x$ and all classes in the corresponding projective span. In particular:

* Two points span a line of size $q$. Any two points in this line span the same line by containment and cardinality.
* Three noncollinear points span a plane of size $1+(q-1)(q+1)=q^2$. Within that plane every pair spans a line in the plane, so it is an affine plane. These planes are uniquely determined by noncollinear triples, again by containment and cardinality.
* A plane and an external point span a space of size $1+(q-1)(q^2+q+1)=q^3$. To see this, choose the base $x$ on the plane. Its projective line of classes and the new class generate a projective plane, possibly the entire local space.

These assertions hold at every base point $x$. All lines and planes generated inside a span stay within it. For $q\ge3$ the plane through a noncollinear triple is also the ordinary span under joining pairs by lines. Indeed two intersecting lines generate their affine plane. In affine coordinates with those lines as axes, each point off the axes lies on a transversal joining the axes, by choosing a direction distinct from the two axis directions and the direction toward their intersection. Equivalently this follows by counting the $q+1\ge4$ directions and works also in non-Desarguesian planes.

**Transitivity of parallelism.** Define lines to be parallel when equal or coplanar and disjoint. The unique parallel at an external point follows from the unique plane on that point and line. It remains to prove transitivity, which cannot be assumed from planar behavior alone.

Take a plane $P$ and a point $x$ outside it. Work inside their $q^3$-point span. There are $(q^3-1)/(q-1)=q^2+q+1$ lines through $x$, of which $q^2$ meet $P$, once each. Thus $q+1$ miss $P$. For any $y\in P$, each line in $P$ through $y$ has a parallel through $x$ missing $P$. Indeed its plane with $x$ meets $P$ precisely in that line. Distinct members of the pencil at $y$ give different parallels through $x$, since otherwise that parallel and $y$ would determine both planes. This accounts for all $q+1$ lines through $x$ missing $P$.

Consequently any one such line $n$ is parallel to a line in $P$ through each $y$. These lines in $P$ are equal or disjoint by uniqueness of a parallel at a point. They form one entire direction in the affine plane $P$. Now if $\ell\parallel m$ and $m\parallel n$ with $\ell,m$ distinct, use $P$ spanned by $\ell,m$. Either $n$ lies in $P$ or it misses $P$, since a parallel through any point of $P$ lies in $P$. In the latter case choose $x$ on $n$. Its line $n$ belongs to the span of $P$ and $x$ because it lies in the plane spanned by $m,x$. The preceding direction argument gives $\ell\parallel n$ as required.

This establishes the [affine axioms for thick linear spaces and their projective completion, Godsil, Sections 13.2–13.3](https://www.math.uwaterloo.ca/~cgodsil/CO434-634/bigGeom2.pdf#page=127). The point and line sizes give dimension $N$ and order $q$. In dimension at least three this is the affine space over a finite field. For $N\ge3$ each original block is line-closed, hence an affine subspace, and its size makes it a hyperplane. There are no repeated blocks by minimality. Their number $qB$ accounts for every hyperplane.

Conversely, take the $q^N$ points of such an affine space with all $qB$ hyperplanes. There are $B$ directions and $q$ hyperplanes in each. Each hyperplane contains $q^{N-1}$ points, every list of $N$ points lies in a hyperplane and each hyperplane has a spanning list of $N$ points. The uniform weighted cover gives equality by the score formula in [Theorem 1](projective.md#1-a-covering-criterion-for-real-scores). Duplicate probes if desired. This proves the theorem. ∎

## 4. A finite tolerance below the affine optimum

Let $q>N$, $m\le m_0$ and $d\le d_0$. If the exact-length loss is at least $1-1/q-\eta$, where
$$
                         0\le\eta<\frac1{8B d_0^2},
$$
then $m=m_0$, $d=d_0$ and the block incidence on the chosen optimal support is affine. This statement concerns the blocks forced by the score inequalities. It does not imply that the scores themselves are exactly binary at positive tolerance.

**Proof.** Put $\alpha'=1/q+\eta<1/N$ and apply the weighted covering reduction. Call a supported point heavy if $w_x>\eta/(1-1/q)$. Its reduced load $(\alpha'-w_x)/(1-w_x)$ is still strictly below $1/q$. Hence every heavy point has degree at least $B$ and every pair involving one has degree at least $C$.

The total mass on light points is at most $2d_0\eta$. The weighted mean degree is at most $B+m_0\eta$. Hence the mass of heavy points with degree strictly larger than $B$ is at most $m_0\eta+2Bd_0\eta$. Counting through a heavy point of degree exactly $B$ gives
$$
 w_x\le 1/d_0+B\eta/(B-C)\le1/d_0+2\eta.
$$
If fewer than $d_0$ heavy points had degree $B$, the total mass would be at most
$$
 (d_0-1)(1/d_0+2\eta)+2d_0\eta+m_0\eta+2Bd_0\eta<1,
$$
using $m_0=qB\le d_0 B$ and the stated tolerance. Thus all $d_0$ points are heavy of degree $B$.

Any block of more than $q^{N-1}$ points now has mass at least
$1-(d_0-q^{N-1}-1)(1/d_0+2\eta)>\alpha'$. Counting incidences forces exactly $m_0$ blocks of cardinality $q^{N-1}$. The same blocks with uniform weights give an exact cover at $1/q$, so Section 3 applies. ∎

## 5. Scope

[Hall, Horsley and Stinson, Theorem 1.2 and Section 4](https://arxiv.org/pdf/2309.00213#page=2) treat a closely related affine threshold for pairwise comparison. Their problem permits a variable number of data groups. They discuss an obstruction to concluding affine-plane existence from a load optimum without the point count. The cardinality condition here matters.

The affine hyperplane construction and its relation to ordinary covering numbers are classical. See [Gordon, Kuperberg and Patashnik, Section 2](https://arxiv.org/pdf/math/9502238#page=2). The specific conclusions here concern real scores, the minimum number of probes, conditional projective rigidity and the finite tolerance. At larger supports the argument does not classify every possible optimal cover. The proofs are written mathematics without a Lean or publication-priority claim.
