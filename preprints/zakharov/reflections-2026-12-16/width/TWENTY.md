# Three ternary readings in four dimensions give exactly twenty

**Theorem.** Let a rational unit configuration in four dimensions admit three independent rational affine readings taking values in $\{-1,0,1\}$. Then it has **at most twenty labels**, with no restriction on the remaining rational coordinate. The [ternary four-cube construction](../center/FOUR.md) attains twenty.

Consequently a four-dimensional example larger than twenty could have at most two independent ternary readings. In five dimensions a binary reading together with three further independent ternary readings gives at most forty labels by applying the theorem on each of the two parallel four-flats.

The proof has two steps. First the twenty-one labels of a hypothetical counterexample would still have to surround the center in projection. Next we use the [four-dimensional census](../center/LAYERS.md) on parts of a configuration where an integral change of height supplies a fourth ternary reading. These parts can overlap. An exact finite check combines their bounds with restrictions on three-dimensional sections.

## The halfspace obstruction at twenty-one

By inheritance retain exactly 21 labels. Write $v$ for their first three coordinates, the given readings. A projected point, line or plane holds at most 2, 4 or 9 labels, respectively, by the capacities in ranks one to three. In particular the projection spans.

If a closed halfspace through zero contains the projection, the [extreme-ray argument](THREE.md#1-the-projection-surrounds-zero-and-generates-the-grid) allows four normals up to signs and permutations. For $001$ two planes suffice. For $112$ the negative last-coordinate layer contains at most two labels at one projected site, and the other two planes hold at most eighteen.

For $011$, let $s$ be the sum of the two active coordinates. Give each active coordinate's zero and positive planes weights one and two. Give the planes $s=0,1$ weights two and one. Each site receives at least four units. The total capacity is at most $9(6+3)=81<84$.

### The diagonal halfspace

For $111$, write $s=v_1+v_2+v_3$. Use the following weighted count with the three coordinate vectors $e_i$.

| Projected set | Number | Weight for each | Capacity for each |
|---|---:|---:|---:|
| $s=0$ | 1 | 3 | 9 |
| $s=1$ | 1 | 4 | 9 |
| $v_i=1$ | 3 | 4 | 9 |
| Line through zero in direction $e_i-e_j$ for $i<j$ | 3 | 3 | 4 |
| Line through $e_i$ in direction $e_j$ for $i\ne j$ | 6 | 2 | 4 |

Every site receives exactly twelve units. At level zero check the origin and the six differences. At level one check the three axes and the three corners with one negative entry. At level two each site belongs to two positive coordinate planes and two lines through axes. At level three all three positive planes apply. The total capacity is 255. The 21 labels would use 252, leaving a deficit of exactly three. Thus precisely one weight-three row is short by one and all other rows are full.

For nine labels on a projected plane, the prism identity of [Peng and Wu, Lemma 2.1](https://doi.org/10.5281/zenodo.25066650) implies that the sum of each projected coordinate is divisible by three. Indeed, the three pairs contribute twice the sum of the three corners. The lifted points span dimension three since a plane holds at most four labels.

On the full plane $s=1$, fix a coordinate. Its negative level has one possible site and hence at most two labels. Its zero and positive levels are lines with at most four each. Of the possible counts summing to nine only $(1,4,4)$ gives a sum divisible by three. Therefore each of the three corners has one label and each positive axis site has two.

Write $A$ for the population at zero, $B_{ij}$ at $e_i-e_j$ and $E_{ij}$ at $e_i+e_j$. Full lines through the axes give $B_{ij}+E_{ij}=2$, so $B_{ij}=B_{ji}$. The three lines through zero have populations $A+2B_{ij}$ of the same parity. A single deficit of one among those lines is impossible. The deficient row must therefore be $s=0$.

With $B$ the sum over all six ordered differences, we now have $A+B=8$ and $3A+B=12$. Thus $A=2$, every $B_{ij}=E_{ij}=1$, and one label is left for $(1,1,1)$. On the full plane $v_1=1$, coordinate two is positive at three labels and negative at two. Its sum is one, contradicting divisibility by three. This excludes the last closed halfspace.

### A second check of the diagonal

The [diagonal replay](check_diagonal.py) checks the weights at all seventeen sites. It also tests a weaker consequence independently of the divisibility argument. The 255 count requires all three positive planes to be full, so use just the first two. Their populations lie in the [projected prism tables](EVEN.md#two-small-planar-tests). Each table must omit the negative corner. Twelve tables per plane and agreement on the shared line leave sixteen ordered pairs.

For each pair, let R be the number of remaining labels needed to reach 21. Only four sites lie outside the two planes. Each plane from the list $v_1=0$, $v_2=0$, $v_3=1$, $s=0$ omits exactly one of those sites, a different site each time. If t labels of the known union are on that plane, its omitted site must carry at least R+t−9. In thirteen cases one lower bound exceeds two. In the other three, the four nonnegative lower bounds sum to more than R. [Counts](check_diagonal.log)

## The finite list still applies

The proper-lattice cases of [the three-reading reduction](THREE.md#1-the-projection-surrounds-zero-and-generates-the-grid) all give at most twenty. Thus the projected affine lattice is $\mathbb Z^3$. [Sections 2 and 3](THREE.md#2-bounding-both-sides-of-the-central-fiber) give an integral height $h$ and two slopes $a,b$ with

$$
a\cdot v\le h\le1+b\cdot v .
$$

Those sections use only that the configuration spans, the origin is interior in projection, the projected lattice is full and $2+9+9$ labels would be too few. Each assertion holds at 21. In particular the form $110$ gives $y-z\le1$ for the ordered difference $b-a=(x,y,z)$. Reflecting the height by $h\mapsto1-h$ replaces $(a,b)$ by $(-b,-a)$ and preserves the difference.

The [checker](check_twenty.py) enumerates the same 2,473 slope pairs in twelfths and verifies an affine bijection of the integral point lists for every discarded pair to one of the 1,213 representatives. Of those, 657 are excluded by the halfspace argument above. For 158 more, counting a coordinate's three layers using their actual affine dimensions and projected site multiplicities gives at most twenty. The remaining 398 have [certificates](twenty_covers.json).

## Two additional restrictions on subsets

**Three-flats without a nine.** By [Peng and Wu, Lemma 2.1](https://doi.org/10.5281/zenodo.25066650), nine unit labels of rank three form a prism when their hull is hollow in the ambient lattice. Apply this in the affine lattice generated by those nine labels. Their hull is hollow there because an interior lattice point could be written as a strictly positive rational average of all nine and also as an integer affine combination, contrary to the unit condition.

Three corners $A_i$ and six other distinct points in three parallel pairs must therefore satisfy

$$
B_{ij}^++B_{ij}^-=A_i+A_j\qquad(i<j).
$$

For each corner triple the checker looks up pairs by their sums and intersects the sets of primitive directions. It requires all nine points to be distinct. A pair direction parallel to a triangle edge would give collinear labels on that edge because the corresponding midpoints agree. Failure of this necessary test gives capacity eight. The checker uses it on 515 subsets.

**Three consecutive height levels.** Each such certificate row supplies an integral vector $n$ and integer $c$. On its selected points the checker verifies

$$
-1\le h-n\cdot v-c\le1 .
$$

The map $(v,h)\mapsto(v,h-n\cdot v-c)$ is invertible and gives a ternary four-cube subset. Its capacity is twenty. If it contains no oriented twenty-point set from the census, the capacity drops to nineteen. If it contains no nineteen-point set, the capacity drops to eighteen by inheritance. The checker expands the [orbit representatives](../center/orbits.json) into 68 and 3,536 masks, respectively. It verifies 9 rows of capacity twenty, 58 of capacity nineteen and 218 of capacity eighteen.

## Certificate arithmetic and replay

There are also 7,888 ordinary flat bounds and 5,722 [forbidden planar quartets](THREE.md#4-exact-finite-certificates). For a chart, a mask's bit zero denotes its lexicographically first point. Each tree branches on excluding or including one undecided point. At a leaf subtract the number of included points in each mask from its capacity. A negative remainder rules out the branch. Otherwise the listed nonnegative integer weights multiply these residual bounds. Add enough individual bounds of one for each undecided point to bring its coverage to at least one million. Add one million for each included point. The resulting cost is strictly below 21 million.

The [replay](check_twenty.log) covers 6,602 binary splits and all 7,000 leaves. Linear programming helped find the weights. The checker uses only standard Python integers and rational numbers. The [separate census](../center/census.py) supplies the completeness of the four-cube masks. The argument is a written proof with finite certificates and has no Lean verification.

From this directory run

~~~bash
set -eo pipefail
env -u PYTHONPATH python3 -B check_twenty.py | diff - check_twenty.log
~~~
