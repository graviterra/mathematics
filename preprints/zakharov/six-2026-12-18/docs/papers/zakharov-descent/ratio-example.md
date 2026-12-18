# Irrational cancellations survive every grouping on seventeen labels

[Algebraic array](switch.md#the-algebraic-configuration) · [Cancellation test](../../../TetraStereo/Combinatorics/ZakharovSixIrrational.lean) · [Extremal criterion](../../../TetraStereo/Combinatorics/ZakharovSixCritical.lean)

The seventeen labels in the linked example satisfy both `Reduced` and
`TwoHeight`, including the universal quantifiers over frames and groups.
They also pass the moment and joint silent-span tests of `Blocked`. Yet one
new binary coordinate violates `Blocked.survives`, and the same projected
labels admit a rational hollow lift. This is a direct calculation of the
predicates. The size hypothesis of `irrational_overlap` does not apply.

## The actual differences

On any active support $S$ the rational span of the comparison differences
with **exact** support $S$ is the whole projected relation space $D_S$.
Indeed, fix a positive list of length $m$ and a signed integral representation
$z$ witnessing activity. For $e\in D_S$ clear denominators by a positive
integer $N$. The signed representation $z+Ne$ gives another comparison
with the same left list. Subtracting the two differences gives $mNe$ up
to sign. The reverse inclusion holds by definition. Consequently
`differences` for any group is precisely the sum of its $D_S$.

Use the [seventeen-label notation](switch.md#the-algebraic-configuration),
dropping $x_5$ from the projection and taking $K=\mathbb Q(s)$, $s^2=-3$.
Write $e_j$ for the difference of the two label indicators at $q_j$,
oriented so $Ye_j=u_j$. For each of the four active facets $J_i$,

$$
W_i=\operatorname{span}_{\mathbb Q}\{u_j:j\ne i\}
    =\ell_i^{-1}(\mathbb Q)\subset K^2.
$$

Indeed the four $u_j$ are a rational basis of $K^2$ and the three displayed
generators have readings $\pm1$. Both spaces have rational dimension three.
Any other nonzero covector reading $D_{J_i}$ rationally up to scale must
be proportional to $\ell_i$. Otherwise the two normalized readings inject
$W_i$ into $\mathbb Q^2$.

Suppose a group $g$ contains $J_i$ and at most one other full facet.
Every $e_j$ with $j\ne i$ belongs to its difference space and to that
of another group, since the pair occurs on three facets. Putting $e_j$
and $-e_j$ in these two components and zero elsewhere gives a cancellation.
Thus the cancellation space for $g$ contains $W_i$. In particular it contains

$$
x=(-\ell_{i,2},\ell_{i,1})\ne0,\qquad sx,
$$

both killed by $\ell_i$. For instance on $J_1$ one can use
$x=(u_4-u_3)/2=(0,1)$ and $sx=u_2-(u_3+u_4)/2$.

## Why regrouping does not help

The four directions have irrational cross-ratio. In the displayed frame
the first two are the axes, and the fourth slope divided by the third is
$-t^2/(1-t)^2=t$ for $t=(1-s)/2$. Thus every frame misses at least one
direction among its rational slopes.

* Assigning each active support to a containing $J_i$ and using $\ell_i$
  supplies one valid grouping. For any grouping admitting `GroupRow` the
  four facets must belong to distinct groups by uniqueness of their
  directions. Pick a missed facet. The pair above proves the full
  conclusion of `irrational_overlap`.
* For an arbitrary grouping, take the group of a missed facet. Its first
  `Compatible` alternative fails. With at most two facets the exhibited pair
  excludes rational coordinates in any frame. A frame coordinate rational
  on both vectors must vanish on $x$, hence be proportional to the missed
  direction, also impossible. With three facets the two-direction option
  fails, and the three pair differences on the *outside* facet $J_l$
  cancel against the group. Its three-dimensional $W_l$ therefore excludes
  `Boundary`. With four facets even three directions do not suffice.
* The same uniqueness proves `no_three` and the frame obstruction. For
  `no_cut`, a group allowed two directions contains at most two facets.
  Every shared-label cover then contains all four pairs. No nonzero
  covector reads all four differences rationally.

For `Reduced`, admissibility and activity are checked in the linked example.
The projected corners span, and a full-support integral mean is impossible
with five positive coordinates summing to four. The four pairs also give
`Full`. A binary joint reading sends their differences into one rational
line, so its height part vanishes. Each $q_j$ bisects $p_j,p_5$, forcing
the projected part to be constant on all corners and hence zero as a
linear form.

## Two more tests and an escape

Moments through degree three already suffice. In a vanishing weighting,
$\prod_{j\le4,\ j\ne i}x_j$ isolates $c_i$. Once those weights vanish,
$x_j x_5$ isolates the pair at $q_j$, and multiplying by a separating
height coordinate kills the individual weights. The corner weights then
vanish by independence.

Every cover in `Blocked.dependent` contains a parent of each $J_i$ since
the incident pair vectors span the height plane. Its joint silent span
contains $D_{J_i}\cap\ker(\ell_iY)$ by restriction of readings. For each
$j\ne k$ the two common facets give independent sign rows on $e_j,e_k$,
so the two kernel lines span the entire pair plane.
Thus all $e_j$ are in the joint span, and hence all $D_{J_i}$ are too.
These generate the global relation space by expressing each midpoint
and each center in the projected corners.

Now put $b=1$ at $p_1,\ldots,p_4$ and one label of each pair, zero
elsewhere. The upper level has $x_5\in\{0,2\}$. An even signed mean forces
one of these two affinely independent lists. On the lower level every
active support lies in a facet on at most
the five labels $p_5$, three midpoints and $c_i$. These five have projected
nullity one. Thus no surviving support can span both heights, disproving
`Blocked.survives`. Explicitly append $b$ and the indicator of the centers.
The lower level now splits into two independent lists as well. This
replacement even retains the original numbers of ones per site on each
facet while dropping the incompatible orderings of the pairs.
