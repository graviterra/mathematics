# Three levels in a hollow spatial projection of a four-dimensional array

[Specified projection bounds](triangle.md#algebraic-formulation) · [Model filters](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/2026-12-15/zakharov/solid/FILTER.md) · [One-height interval test](replacement.md#an-elementary-restriction-with-one-free-coordinate)

**Theorem.** Let an admissible algebraic array of affine dimension four have a specified rational projection $P$ of dimension three whose convex hull has no interior lattice point in its generated affine lattice. Suppose $t$ is affine on $P$ and takes precisely the three values $0,1,2$. Write $(a,b,c)$ for the three populations, reversing the order if necessary so $a\le c$.

* At twenty labels the only profile is $(6,8,6)$, and the spatial projection is the cube with one label at each vertex and two at each face center.
* At nineteen labels the following are necessary alternatives.

| Middle $b$ | Outer populations $(a,c)$ |
|---:|---|
| 9 | $(1,9),(2,8)$ |
| 8 | $(2,9),(3,8),(5,6)$ |
| 7 | $(3,9),(4,8),(6,6)$ |

The list at nineteen is an upper bound on the possibilities. In particular among the profiles with both ends at least five, exactly $(5,8,6)$ and $(6,7,6)$ occur. These are obtained by deleting one label in the [twenty-label cube construction](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/reflections-2026-12-16/plane/TWENTY.md#a-second-construction-in-lean). Its first three coordinates have odd sum at every site, so the center of the cube is excluded from the generated affine lattice.

The spatial projection hypothesis matters. The theorem applies in particular when the full rational projection has dimension three. A single three-valued reading on an arbitrary four-dimensional rational unit configuration does not supply the required projection by itself. This written argument uses middle-nine and finite checks, with no new Lean verification.

## Twenty labels

The projection leaves one height. By [terminal specialization](triangle.md#rational-specialization-and-supports) we may work with a rational unit configuration preserving $P$. A projected point, line and plane have capacities two, four and nine. By the [spatial classification](spatial.md#coordinates-and-covers) and the specified rank-one and rank-two bounds, at nineteen or more labels we are in one of the twelve bounded models. In the [filter](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/2026-12-15/zakharov/solid/FILTER.md) use the covers and the moment exclusions of models 2 and 9. The final cube parity exclusion requires a further triangular projection and is omitted. This leaves models 3, 8, 10 at twenty, and also 11, 12 at nineteen.

Use the [twenty-label population calculation](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/2026-12-15/zakharov/TWENTY.md) before its additional projection tests. Model 10 has loads $9,9,2$ in its vertical coordinate. In model 8, with four nonnegative integer numerators adding to three, the uniform profile has loads $8,9,3$ in any one numerator. In each of the other profiles take either numerator outside the distinguished pair of indices. It has loads $9,9,2$. These are all impossible by [middle-nine](tetrahedron.md#two-tests-on-lines). We can use any such reading, regardless of the prescribed $t$.

In model 3 summing the twelve diagonal bounds forces the six center loads to be two and the eight vertex loads to be one, as in the filter. Color the vertices red and blue by parity in abstract unit cube coordinates. Every red pair has an occupied midpoint so their $t$ values have the same parity. Opposite vertex sums are two, since the range is $[0,2]$ and the cube is centrally symmetric. Thus all vertices have the same parity, necessarily even. The four red vertices have barycenter the cube center, so two have value zero and two have value two. The same holds for blue. The six faces have center readings given by the six red pair averages, four of them one. This gives $(6,8,6)$.

## Nineteen labels. A constraint from short averages

At an occupied projected site $v$ write $n_v\in\{1,2\}$ for its load, $y_v$ for its lower height and $g_v>0$ for the height difference if it is double. For a singleton, set $g_v=0$. At each occupied $q$ use every multiset of $m=2,3,4$ other occupied projected sites with
$$
mq=\sum_v w_v v,\qquad \sum_v w_v=m .
$$
Use $w_v$ for the multiplicities. Put $D=\sum_v w_v(n_v-1)$ and $S=\sum_v w_v y_v-m y_q$ for this multiset.

For all these tests at $q$ there is a **common** number $\delta_q>0$. It is required only if at least one such multiset exists. The following are necessary.

1. If $n_q=2$ then $g_q=\delta_q$.
2. Each participating double site has $g_v=k_{qv}\delta_q$ for a positive integer $k_{qv}$, common to all its occurrences at $q$. We have
   $$
   D\ \le\ \sum_{v:n_v=2}w_v k_{qv}\ \le\ m-n_q .
   $$
3. We have $S=j\delta_q$ with integer $j$ in the following ranges.
   $$
   \begin{array}{ll}
   1\le j\le m-1-D & (n_q=2),\\
   1\le j\le m-D\ \text{ or }\ -m\le j\le-1-D & (n_q=1).
   \end{array}
   $$

Indeed take all labels over $q$ together with all labels at all participating sites. There is a positive representation of $q$ on this whole set by averaging the representations and mixing in the center. Let $\delta_q$ generate the height image of the integral projected relations on this set. That image is nonzero, since otherwise the heights would be affine in the projection and the signed center label would give a forbidden agreement. Signed heights over $q$ form $y_q+\mathbb Z\delta_q$. Heights of all-positive averages at $q$ form an open interval missing this coset. Its closure contains all readings over $q$ by mixing, hence lies in one closed cell between successive signed heights.

If $q$ is double its two heights are therefore the two ends of that cell. If it is single its height is one end. An exterior average cannot equal any actual center height by extremality of that label. The readings $S$ and $S+\sum w_vg_v$ are multiples of $\delta_q$ by the projected relations, as are all gaps. Dividing the cell bounds by $\delta_q$ after multiplying by $m$ gives the inequalities, with strictness at actual center heights. Replacing each participating $k_{qv}$ by one in the bounds for $j$ only weakens them.

## Reproducing the count

Use the [model coordinates](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/2026-12-15/zakharov/solid/ten.json) numbered from one. Enumerate loads from zero through two totaling nineteen. Use all lines through two model positions and planes through three noncollinear ones, retaining each maximal list of positions once. Only lists of at least three and five positions respectively need testing.

For a plane of mass nine use the [nine-point prism condition](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/reflections-2026-12-16/lower16/MIDDLE_NINE.md#the-last-profile-with-two-points-on-one-end-and-nine-on-the-other). These nine labels span dimension three. Enumerate an unordered triple of projected corners with repetitions allowed. For each corner pair take any unordered pair of plane positions with the same sum. Require the three chosen differences to be parallel and nonzero, or all zero. Keep the resulting tallies with loads at most two. Indeed the three parallel pairs of the lifted prism project to pairs of exactly this kind.

The initial lists below can be generated as follows.

* In model 3 require only the line bounds. In model 8 use the [588 sorted profiles](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/2026-12-15/zakharov/EIGHT.md). Equivalently sort the four indices by three times the opposite center load plus the vertex load, allowing ties. Impose the line bounds and on each plane given by a numerator zero or one require at most nine and, at nine, each numerator sum divisible by three. For speed choose the four vertex and center loads first, then group the directed edge positions $2e_i+e_j$ by $j$. Bound each remaining column by its maximum using just the tests within the column and the already fixed loads.
* In models 10, 11, 12 use the two planes $z=0,1$ and the apex. Loop over apex loads one and two, and loads eight and nine on each plane totaling nineteen with the apex. On each of these two planes of mass nine use the prism test immediately, otherwise enumerate the loads at its positions directly. Require the line bounds throughout.

The next columns impose successively the cap nine on every plane, the prism test on every nine, and $D\le m-n_q$ for all short averages above.

| Model | Initial | Plane caps | Prisms | Short averages | With a profile outside the theorem | After equations |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 14 | 14 | 14 | 14 | 0 | 0 |
| 8 | 588 | 588 | 233 | 192 | 72 | 0 |
| 10 | 9442 | 4951 | 616 | 331 | 6 | 0 |
| 11 | 1 | 0 | 0 | 0 | 0 | 0 |
| 12 | 789 | 16 | 6 | 0 | 0 | 0 |

For the penultimate column choose any affine basis of four occupied positions and try the $3^4$ assignments of ternary values there. Extend affinely and require that precisely $0,1,2$ occur on occupied sites. Compute the three masses and count the table once if any resulting profile lies outside the stated list.

For the final column use only homogeneous linear equations over $\mathbb Q$ on variables $y_v$, the double-site gaps $g_v$, and the active $\delta_q$. Start with $g_q=\delta_q$ at every tested double center. Make one list of candidate equations $g_v=k\delta_q$ for each participating double site and center, starting at $k=1$ and ending at the minimum over its occurrences of
$$
1+\left\lfloor\frac{m-n_q-D}{w_v}\right\rfloor .
$$
This follows from item 2 by charging all other doubles just one per copy. Make one more list $S=j\delta_q$ for each multiset using item 3. Visit lists in increasing order of length and branch on one equation from each. Stop a branch if any gap or any $\delta_q$ is forced to zero, by checking if its coordinate row lies in the span of the equations chosen so far. No branch reaches the end with all these variables still permitted to be nonzero. This proves the claimed exclusions. $\square$
