# The even four-cube with arbitrary heights

**Theorem.** A rational unit configuration in dimension five whose first four coordinates belong to the 41 even-sum sites of $\{-1,0,1\}^4$ has at most 42 points. The fifth coordinate is unrestricted.

Write $O,R,C$ for the total populations of the origin, the 24 roots $\pm e_i\pm e_j$, and the 16 corners. Suppose $O+R+C=43$, discarding labels if necessary. A projected site holds at most two labels, a projected line four, a projected plane nine. For a direction through opposite roots write $r$ for their combined population. Thus $r\le4-O$. There are twelve root directions.

## Two small planar tests

We use the structure of a rank-three nine in [Peng and Wu, Lemma 2.1](https://doi.org/10.5281/zenodo.25066650), in the form described in the [prism note](../plane/PRISM.md). It consists of three corners and three pairs. Each pair has sum equal to the sum of the corresponding two corners. All three pairs are parallel.

Consequently when a projected plane in this problem contains nine labels, record its sites in a two-dimensional grid. The three projected corners may coincide. The three projected pairs are either all collapsed or all have the same direction. Their sums are prescribed by the projected corners. On a $3\times3$ square the sum and direction determine the unordered pair uniquely whenever it exists. The [integer check](check_even.py) verifies this and tries the three corners with repetitions and every available direction, including collapse. After imposing the point and line bounds there are just 25 possible population tables. Necessity is sufficient. We need not lift these tables back to three-space.

* A hexagon of projected sites $\pm u,\pm v,\pm(u+v)$ and its center has the square-grid description with two opposite corners deleted. Every surviving nine on it occupies its center.
* On the complete grid, call the two sums of populations on opposite side-midpoints the root counts. For an unoccupied center a nine requires root counts 3 and 4. With one label at the center, the two root counts are $(2,2),(2,3)$ or $(3,3)$ up to interchange. A $(2,2)$ table splits both counts as $1+1$. A $(2,3)$ table splits the smaller count as $0+2$ and the two sums on opposite grid corners as 0 and 3.

## The sixteen hexagons

For each triple of different coordinate indices take the plane supported there given by a signed sum of those three coordinates equal to zero. Negating the form has no effect, so there are sixteen planes. Each consists of the origin and the six roots of such a hexagon. For example with all positive signs they are the differences of pairs of coordinate vectors.

Each plane holds at most eight root labels. With the origin occupied this follows from the capacity nine. Otherwise it follows from the first planar test. Each root lies in four such planes, giving
$$
R\le32.
$$

## The three partitions

Partition the four coordinate indices into two unordered pairs. Each pair supplies two root directions, the sum and the difference of its two coordinate vectors. Write $a,b$ for the corresponding two counts on the first pair and $c,d$ on the second. Put $W=a+b+c+d$ and use a partition with largest $W$. Each root direction occurs in one partition, so $R\le3W$.

Choose one direction from each pair with primitive representatives $u,v$. Their span has all nine grid sites $i u+j v$, $i,j\in\{-1,0,1\}$. They comprise the origin, four roots, and four corners. As the choices vary over this partition's four grids, the corners occur exactly once and each of its roots twice. Therefore
$$
 C\le 32-4O-2W+E
$$
where $E$ counts how many of the four grids can reach nine under the second planar test. When $O=0$, count the pairs of directions with combined population seven. When $O=1$, count those with combined population four, five or six. When $O=2$, simply take $E=4$.

If $O=2$, then $W\le8$ and $O+R+C\le2+3W+28-2W\le38$. For $O=0,1$ we require
$$
 43\le O+\min(3W,32)+32-4O-2W+E.
$$
The [four-number check](check_even.py) tries $a,b,c,d$ from zero through $4-O$ in this inequality. At $O=0$ only $W=10,11$ with $E=1,2$ survive. At $O=1$ only $W=10,11$ with $E=4$ survive.

### No labels at the origin

The positive $E$ gives a direction of count four in the chosen partition. Each of the four hexagon planes containing it has room for at most four other root labels. Those four planes together count each of the eight directions outside this partition exactly once. Indeed any outside direction shares just one coordinate index with the given direction. The two choices of signs determine a unique signed-sum plane up to overall negation. Thus $R\le W+16$. We obtain
$$
 R+C\le W+16+32-2W+2=50-W\le40.
$$

### One label at the origin

The chosen partition has a direction of count three. The same hexagon argument gives $R\le W+20$. For $W=11$, this yields at most $1+31+10=42$ labels.

Hence $W=10$. Equality requires $R=30,C=12$. Every partition now has weight ten and every grid in every partition is a nine. By the square test each root count is two or three. There are two of each in a partition.

The two directions on a given coordinate pair must have the same count. Otherwise both coordinate pairs in the partition have one direction of count two and one of count three. A fixed direction of count two then occurs in both a $(2,2)$ and a $(2,3)$ grid. It would have to split as both $1+1$ and $0+2$, impossible.

It follows that all grids are of type $(2,3)$. Regard an antipodal pair of corners as a single class and assign it the sum of the two populations. Any two distinct classes with equal sign product occur together as the two opposite-corner classes in some grid. Indeed representatives differ in exactly two signs, and their half-sum and half-difference are roots on complementary coordinate pairs. The square test therefore requires the values on every pair of classes with equal sign product to be 0 and 3 in some order. There are four such classes for each product. Even three classes cannot obey this requirement. This is the final contradiction.

[Replay output](check_even.log) · [Full-lattice consequence](README.md)
