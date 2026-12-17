# Matching by trisection with four labels per minimal collision

**Written proof, 16 December 2026.** This gives an alternative to proving a quadrilateral lemma for each face. The argument uses the definitions in `TernaryPool`, `TernaryRoots`, `TernaryStars` and `TernaryThird`. Lean checks [a version for unit configurations](../lean/TetraStereo/Combinatorics/TernaryMatch.lean). That version uses the unit condition to obtain the line bound and replaces the reservations below by [disjoint sets of residues](../lean/TetraStereo/Combinatorics/TernaryBank.lean). Section 1 and the extension to arbitrary point sets remain written arguments.

## Statement

Let a finite set of distinct original points $v_i$ belong to a set $G$ of good points in $\mathbb Z^d$. Each good point $x$ has a pattern $I(x)$ contained in a finite set of markers. Write $r(x)$ for reduction modulo three.

Assume the following two conditions.

1. **Steps.** For distinct $x,y\in G$ with $r(x)=r(y)$, the trisection point $(x+2y)/3$ belongs to $G$, has pattern $I(x)\cap I(y)$ and differs from every original point. Applying this to both orders gives both trisections.
2. **Four labels.** Call $I(x)\cap I(y)$ for such a pair a *hit*. For each inclusion-minimal hit $B$, at most four original labels $i$ satisfy $B\subseteq I(v_i)$.

Choose one root in each original residue class. Let $p(i)$ be the root of the class of $i$. For every label one can assign a good point $w_i$ so that

* all the $r(w_i)$ are distinct,
* roots keep their original points,
* every nonroot uses a residue absent from all original points, and
* $I(w_i)\subseteq I(v_i)\cap I(v_{p(i)})$.

These are the requirements of `Assigned`. Neither a geometric model for the markers nor a separate noncollinearity assumption is needed. In the intended application one still has to establish Steps and the four-label bound for the chosen set of clean points.

## 1. Lines under trisection

**Lemma.** A line containing a collision has at most two original points. Every line has at most three.

Integer points on a line through two integer points are integer translates of one primitive direction. Indeed, divide the difference of the two points by the gcd of its coordinates. An integral linear combination of the resulting coordinates equals one, so every scalar multiple of this direction with integer coordinates has an integer scalar. Thus any line meets at most three residue classes.

On a line with a collision choose a shortest pair of distinct congruent good points $x,y$. Such a pair exists by discreteness of squared distances. Set $d=(y-x)/3$. In the coordinate $t$ along $x+t d$, the points $0,1,2,3$ are good. Also $r(d)\ne 0$, since otherwise $0,1$ would give a shorter collision. These four points therefore account for all possible residues of integer points on the line.

First, every good point on the line has integer $t$. Indeed, the possible $t$ lie in $\frac1{|d_j|}\mathbb Z$ for any fixed $d_j\ne0$. If there were a nonintegral good $t$, choose one minimizing the distance to $[0,3]$. Some $l\in\{0,1,2\}$ has its residue. Inside the interval this gives a collision at distance strictly less than three in the $t$ coordinate. Outside the interval $(t+2l)/3$ is a strictly nearer good point, still nonintegral because $t=3((t+2l)/3)-2l$. Both outcomes contradict the choices.

Next the set of good integer indices is consecutive. If it has a gap on the right, let $m\ge4$ be the first missing index and $n>m$ the next good one. Pick $l\in\{m-3,m-2,m-1\}$ congruent to $n$ modulo three. Then $(2n+l)/3$ is a good integer strictly less than $n$ and at least $m$, since $2n+l\ge3m-1$. This contradicts the gap. The change $t\mapsto3-t$ covers the left. The argument allows unbounded sets of good points.

Every interior index of a consecutive interval containing at least four indices is an interior member of some four consecutive indices. It is therefore a trisection and cannot be original. Only the endpoints can be original. This proves the lemma.

## 2. The only possible local shortage

For a minimal hit $B$ let

* $X_B=\{i:B\subseteq I(v_i)\}$,
* $O_B=\{r(v_i):i\in X_B\}$,
* $A_B=\{r(x):x\in G,\ I(x)=B\}$,
* $F_B$ be $A_B$ with all original residues removed.

If a good point has residue in $A_B$, its pattern contains $B$. Otherwise it would collide with a point of exact pattern $B$ and give a smaller hit. Thus distinct minimal hits have disjoint pools $A_B$, and $|A_B\cup O_B|=|F_B|+|O_B|$. These are the containment, disjointness and availability facts in `TernaryPool`.

Call $B$ **short** if $|A_B\cup O_B|<|X_B|$. At such a $B$, every good point of exact pattern $B$ is alone in its residue among all good points. To see this, suppose $x$ is such a point and a distinct good $y$ shares its residue. On their line choose a closest good point to $x$ distinct from it and of the same residue. Its pattern contains $B$. Both trisections have exact pattern $B$. They and $x$ have three distinct residues by the minimal distance choice. These exhaust $A_B\cup O_B$, since $|X_B|\le4$, and force $|X_B|=4$.

By the line lemma some original point indexed by $X_B$ is off this line. Take an integral affine function $h$ vanishing on the line and nonzero at that point. Such a function exists by taking a nonzero coordinate minor against the line direction. Any good $z$ of pattern containing $B$ and residue in $A_B\cup O_B$ can be matched to a point $u$ of exact pattern $B$ on the line with the same residue. When $h(z)\ne0$, the good point $(z+2u)/3$ has exact pattern $B$ and nonzero height $h(z)/3$. Iteration starting at the off-line original contradicts descent of positive integer absolute heights. This is the argument of `TernarySlice.isolated`.

The two trisections of a pair witnessing $B$ are distinct nonoriginal points of exact pattern $B$. Their residues are distinct and fresh by isolation. Since $X_B$ is nonempty at a shortage, we conclude

$$
|X_B|=4,\qquad |O_B|=1,\qquad |F_B|=2.
$$

There are exactly two nonoriginal good points of exact pattern $B$. In particular **at most one unordered collision pair has intersection exactly $B$**. Its two trisections $a,b$ determine the unordered endpoints $\{2a-b,2b-a\}$.

## 3. A reservation for a child with only one minimal hit

For a nonroot child $i$, set $E_i=I(v_i)\cap I(v_{p(i)})$ and let $D_i$ be the set of minimal hits contained in $E_i$. This set is nonempty because $E_i$ is a hit. For each minimal hit $B$, put $K_B=\{i:B\in D_i\}$. There is at least one index of each residue in $O_B$ left outside $K_B$ inside $X_B$. For any child in $K_B$, its root is such an index. Thus

$$
|K_B|\le |X_B|-|O_B|.
$$

This is `Rooted.budget`. In particular $|K_B|\le3$ at a short $B$. Call a child single if $|D_i|=1$.

For each short $B$ with at least two single children in $K_B$, choose one of those children $i$ with $E_i\supsetneq B$. It exists by uniqueness of the unordered collision pair for $B$. Different children have different unordered edges because each edge has exactly one nonroot.

There is a good point $u_i$ of exact pattern $E_i$ whose residue differs from the common original residue of $X_B$. Starting with the edge endpoints, retain one endpoint and replace the other by the nearer trisection until its residue changes. While the residues agree the process shortens a nonzero integer segment by a factor three, and each new point has exact pattern $E_i$.

The chosen residue $r(u_i)$ is fresh. If an original point shared it, the two points would be distinct by Steps. A minimal hit below their intersection would lie in $D_i=\{B\}$, placing that original label in $X_B$ with the wrong residue. Also $r(u_i)$ is in no pool $A_C$ of any minimal hit $C$. Containment would imply $C\in D_i$, hence $C=B$. Isolation at $B$ would force $I(u_i)=B$, contradicting strict containment.

Finally these reserved residues are distinct across the chosen children. Equal points have equal patterns and hence equal sets $D_i$. Distinct points of the same residue would yield a minimal hit common to both sets $D_i$. Neither outcome is possible for two different chosen minimal hits. Assign the reserved points now and remove the chosen children, leaving all pools $F_B$ untouched.

## 4. Weighted counting and Hall's theorem

Give each remaining incidence $(i,B)$ with $B\in D_i$ weight two if $i$ is single and weight one otherwise. Each remaining child receives total weight at least two. At any minimal hit $B$ the total weight is at most $2|F_B|$.

* For a hit without a shortage, $|K_B|\le |X_B|-|O_B|\le |F_B|$.
* For a short hit with a reservation, at most two children remain, so the weight is at most four.
* For any other short hit, there are at most three children and at most one single child. Again the weight is at most four.

Give each remaining child access to the union of $F_B$ over $B\in D_i$. For any subset $S$ of remaining children, let $D(S)$ be the union of these sets of hits. Summing the incidence weights over $S$ gives

$$
2|S|\le 2\sum_{B\in D(S)}|F_B|
=2\left|\bigcup_{B\in D(S)} F_B\right|.
$$

The equality uses disjointness. Hall's theorem supplies distinct fresh residues to the remaining children. For each, choose a good point of exact pattern $B$ witnessing the assigned residue. Its pattern is contained in $E_i$. The reservations have the same containment property and use residues outside all these pools. Keeping the roots completes the assignment.

## Why a separate argument is useful

Steps and the four-label bound alone do not imply `LocalSupply`. Take $v_i=3e_i$ for $1\le i\le4$ in $\mathbb Z^5$, and as additional good points take all $e_i+2e_j$ for $i\ne j$. The latter have pairwise distinct nonzero residues. Only original points collide. Give every original point a common marker $b$. For every unordered pair except $\{1,2\}$ give its two endpoints an additional marker unique to that pair. Set the pattern of each trisection equal to its endpoints' intersection. This satisfies Steps. The unique minimal hit $\{b\}$ contains four labels and has only two fresh residues, so its total supply is three. The global assignment nevertheless exists, as proved above.

This example uses abstract patterns. It does not assert that such patterns arise from the maximal supports of a unit configuration.
