# Four probes give strict drops at four and eight copies

**Graviterra** · Independent composition

[Guide](CONVEXITY.md) · [Small budgets](FINITE-HELLY.md) · [Eventual stabilization](FINITE-STABILIZATION.md) · [Exact eventual result](CEILING.md) · [Full grid search](FOUR-SPECTRUM.md) · [Smooth vertices](SMOOTH-FOUR.md)

With four real additive probes, the largest minimal premise is **nonmonotone** in the finite copy budget. The same holds when we require that just one nontrivial rule is present and disappears at the next copy.

| Budget $N$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $J(4,N)=H(4,N)$ | 4 | 7 | 12 | **11** | 12 | 12 | 13 | **12** | 13 | 13 | 13 |

The first four values have direct proofs. The next seven use finite integer exclusions for the upper bounds. The global maximum 14 is attained at budget 29 and at every budget from 38 onward, with additional intervening budgets in [the construction](CEILING.md).

This is the smallest possible dimension, by [the exact values with up to three probes](FINITE-STABILIZATION.md). The earliest possible drop in any dimension is from three to four copies, by the [first three formulas](FINITE-HELLY.md#3-exact-small-budgets). For a fixed table the set of available words grows and its closure can only shrink. The maximum size of a *minimal* implication across all tables has no such monotonicity.

## 1. The obstruction at budget four

Work with an empty set of available frequencies in convex position, using primitive nonnegative count representatives as in [the reduction](FINITE-HELLY.md#1-reduction-to-empty-polytopes). No positive combination of two or more different representatives can lie on a ray with primitive cost at most four. Indeed, its normalization would be an available point expressed by a nontrivial convex combination of the selected frequencies.

The [parity bound](FINITE-HELLY.md#2-parity-and-the-top-two-layers) permits at most one representative of each nonzero parity pattern. At most seven patterns have even weight. Let $s$ and $t$ count representatives of parity weights one and three respectively. We prove $s+t\le4$.

The weight-three representatives are triangle centers $B_i=\mathbf1-e_i$, one on each face opposite $i$. We have $t\le3$, since all four would generate the central point $\mathbf1$. If $t=0$, the assertion follows from $s\le4$. Otherwise no unit vector can occur, since its sum with a triangle center costs four. Thus the weight-one representatives are edge trisections $e_i+2e_j$, with distinct singleton indices $i$. At most one lies on each edge, since both would generate the midpoint.

A triangle has at most two selected trisections. Three with distinct singleton indices would have to go cyclically around the triangle, generating its center. If the center is selected, at most one trisection can be present. Indeed, write its center as $B=(1,1,1)$ on these coordinates. Up to relabeling there are just two cases with two trisections, because the common singleton index is forbidden. Both produce a forbidden count ray,
$$
 \frac{(2,1,0)+(2,0,1)+2B}{3}=(2,1,1),\qquad
 \frac{(2,1,0)+2(0,2,1)+B}{3}=(1,2,1).
$$
With $t=1$, counting incidences of trisections with faces gives $2s\le1+3\cdot2=7$. Thus $s+t\le4$.

If $t\ge2$, the trisection $e_i+2e_j$ cannot coexist with both $B_i,B_j$, since
$$
 B_i+2B_j+(e_i+2e_j)=3\mathbf1.
$$
Thus every trisection lies on at least $t-1$ of the selected faces. Each such face contains at most one, so $(t-1)s\le t$. For $t=2,3$ this gives $s\le2,1$ respectively. Again $s+t\le4$.

The total is at most $7+4=11$. The [cube with two anchors](ABRUPT.md#3-at-least-as-many-slots-as-probes) attains 11 with an immediate exit, proving both equalities at four.

## 2. Twelve rivals before and after the drop

Take the following twelve rays, indexed cyclically modulo four,
$$
 \mathbf1-e_i,\qquad e_i+e_{i+1},\qquad e_i+2e_{i+1}.
$$
These are [the optimal configuration for budget three](FINITE-HELLY.md#3-exact-small-budgets) using a four-cycle. All are extreme, and their cone contains no other nonzero integer ray of cost at most three. The upper bound at three is $\binom43+\lfloor4^2/4\rfloor+4=12$. The frequency of $\mathbf1$ is new at cost four and lies in the hull, so [the winning-word criterion](ABRUPT.md#1-allowing-a-specified-winning-word) gives $J(4,3)=12$.

For $c$ in the cone, put $u=c_1+c_3$ and $v=c_2+c_4$. Every generator satisfies $u\le2v$ and $v\le2u$. Consequently any integer vector on an unselected ray has $u,v\ge2$. Indeed if one were at most one the ordinary length would be at most three.

For **every even exit $T=2s+2$ with $s\ge1$**, give the four coordinates costs $\lambda=(1,s,1,s)$. All twelve rays cost at most $2s+1<T$, since their pairs $(u,v)$ are $(1,1),(1,2),(2,1)$. Any unselected ray costs at least $2+2s=T$ and $\mathbf1$ attains that cost. This cost vector is the column sums of a nonnegative unimodular matrix. For example add $s-1$ copies of the first column of the identity to each of columns two and four.

As in [the transport proof](FINITE-STABILIZATION.md#1-moving-an-empty-set-of-frequencies-to-a-prescribed-exit-time), applying this matrix to the rays preserves extremality and emptiness through $T-1$. A new frequency enters their hull at $T$, giving $J(4,T-1)\ge12$. Taking $T=6$ proves the increase immediately after the dip. ∎

## 3. Two finite exclusions at five and six copies

Combining the last construction at $T=6$ with [the two-layer construction](NEAR-PARITY.md#3-even-budgets-and-equality-for-sd-2) at every even budget $N\ge6$ yields $J(4,N)\ge12$ for every $N\ge5$. The two independent finite searches below give the upper bound 12 at $N=5,6$.

| Budget | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| $J(4,N)=H(4,N)$ | 4 | 7 | 12 | 11 | 12 | 12 |
| Evidence for upper bound | Formula | Formula | Formula | Section 1 | Exhaustion | Exhaustion |

These are exact integer computations on two specified grids. There is no inference to larger budgets. A configuration with at least thirteen contacts would contain a thirteen-point subconfiguration, using thirteen of the fifteen nonzero parity classes. For a test ray $y$ of old cost, a positive combination of at least two distinct contacts proportional to $y$ is forbidden, whether $y$ is itself selected or not.

### First search by signed minors

[Standard-library verifier](checks/four_probes.py) · [Output](checks/four_probes.log)

Enumerate every primitive count vector of old cost, 103 at budget five and 161 at six. Order by parity class. Recursively choose at most one per class. Keep a mask of the later choices still possible and stop a branch if the number of available classes is insufficient. The following exclusions only remove impossible subsets.

1. Exclude a pair $p,q$ if their costs sum to at most $N$, or their two-by-two minors have gcd greater than one. In the second case the columns are dependent modulo a common prime. A nonzero combination with coefficients in $[0,1)$ then gives an integral vector. Both coefficients are positive by primitivity. Reflect it through $(p+q)/2$ if necessary to make the sum of its coefficients at most one. This gives a forbidden point.
2. For each $y$ use the alternating three-row minors of $p,q,y$ as a normal $h_{pq}$. For $p,q,r$ in order, if $h_{pq}\cdot r=0$ and $h_{pq}\ne0$, then $r=ap+bq+cy$. In the same nonzero coordinate, $h_{pr}=b h_{pq}$ and $h_{qr}=-a h_{pq}$. If their signs certify $a,b<0$, then $r-ap-bq=cy$ is forbidden. Here $c>0$ by nonnegativity. Only $y$ of support at least three need be tested for this pruning.
3. For $y$ of full support, quotient by its span. The signs of oriented three-vector determinants in that quotient are given, up to a common sign, by $h_{pq}\cdot r$. For four selected points the four alternating cofactors give a dependence in the quotient. If all are nonzero of the same sign after alternation, then a positive combination of the four points is proportional to $y$. Bit intersections test all possible fourth points at once.

The search exhausts the branches after 14,332 and 165,571 nodes respectively. It also independently checks the bound at four, including all 2,960 choices from five distinct odd classes. Of those, 2,204 have a pair obstruction with coefficients one or two, and the remaining 756 have a triple obstruction with these coefficients.

### Second search by separating planes

[Independent NumPy verifier](checks/verify_dual.py) · [Output](checks/verify_dual.log)

This method takes all $\binom{15}2=105$ possible pairs of omitted parity classes. It excludes pairs and triples by testing positive integer coefficients up to six. An untested positive combination only makes the search retain extra candidates.

At every full-support old ray $y$, a valid set admits a linear form zero at $y$ and strictly positive on every selected ray other than $y$. Indeed the normalized $y$ is outside the hull of all selected frequencies except possibly itself. Quotient by $y$ to get three coordinates. A generic change of a strict separating form until a first nonzero projected point $a$ is tight leaves all points outside the line through $a$ strictly on one side. Quotient by $a$ to get two coordinates. The possible signs of the strict separators on the nonzero planar projections are given by sectors between consecutive normal directions. The verifier tests both orientations on each boundary with both signs of a small tie-breaking rotation. Parallel points projecting to zero are allowed automatically. This enlarges the search safely.

The two searches use different criteria and enumeration orders. The second visits 107,002 and 940,077 nodes, with no surviving thirteen-point family. See [reproduction instructions](checks/README.md). Neither search is a Lean proof.

## 4. The second drop and the next three budgets

For budget seven and every budget at least nine, [thirteen private contacts](THIRTEEN.md) give an immediate exit. At eight the two-layer construction still gives twelve. The [finite search](FOUR-SPECTRUM.md) with [its log](checks/four_spectrum.log) rules out fourteen at seven, nine, ten and eleven, and rules out thirteen at eight. This yields the rest of the table. At seven and eight the signed-minor method of Section 3 gives the same exclusions in [181,603 nodes](checks/four_probes.log) and [7,054,156 nodes](checks/four-probes-eight.log) respectively.

The drops occur when the new grid supplies additional convex combinations which forbid the previous configuration size. The bounds above concern a different choice of optimal score table at each budget. They do not imply that a fixed label can lose a strict exposure it already possesses.

If fourteen contacts are present, [parity descent](DESCENT.md) supplies a top vertex. Under the additional condition that its primitive edge directions form a lattice basis, [a further finite classification](SMOOTH-FOUR.md) forces budget at least 29 and gives three configurations at 29. The [quotient calculation](QUOTIENT-FOUR.md) excludes simple tops of indices two through six and gives an upper bound of 1,806 on the index for a simple top through 29. It leaves other cases open.
