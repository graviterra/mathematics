# Triangle projections missing a corner in a middle layer of eight

**Claim.** In a rational unit configuration in three equally spaced parallel layers of dimension at most four, with eight labels in the middle and at least 21 labels in total, no two independent integral affine readings of the middle section lattice can send that entire section into the triangle of nonnegative coordinates $p_0+p_1+p_2=2$, even if the middle labels miss one or more corners. Here the dimension bound applies to the full configuration. We use its generated affine lattice.

This closes a distinction in the [middle-eight argument](MIDDLE_EIGHT.md). If the labels in the middle layer miss a corner, one of the coordinates takes only 0 and 1 on those labels. A cross midpoint exceeding 1 in that coordinate could still lie inside the triangle. The calculation below rules out the triangle itself. The result does not exclude configurations whose cross midpoints overrun the triangle.

## Reduction to three small tables

Write $A,X,B$ for the layers at $t=0,1,2$. As in the [middle-nine argument](../lower16/MIDDLE_NINE.md), use the line, plane and three-dimensional caps of 2, 4 and 9 for a unit configuration. We use [Peng and Wu, Proposition 4.1](https://doi.org/10.5281/zenodo.25061344) for the structure of a nine in dimension three. Its vector sum is three times the sum of three prism corners. Thus the sum of **each integral affine reading** on any such nine is divisible by three.

Suppose all middle labels and all cross midpoints $(a+b)/2$ belong to the triangle under the readings. The coordinate $t$ is primitive since adjacent layers occur. Extend the three readings integrally to the whole lattice and add separate integer multiples of $t-1$ so that each has minimum zero on $A$. Each is then nonnegative on $B$ by the midpoint condition. The sums of the coordinates are constant on each layer and the two outer sums add to four. Neither can vanish, since each outer layer has at least four labels and a single site holds at most two. If both sums are two, counting the three sides and the three midpoint fibers of the entire projected configuration gives twice its size, at most $3(9+4)=39$. Thus after reversing layers if needed the three sums are $1,2,3$.

Retain 13 outer labels. There are $n=4,5$ or $6$ on $A$, since $B$ holds at most nine and $A$ has three sites of capacity two. On each layer any coordinate level contains at most four labels. Write $a_i,x_i,b_i$ for the counts on $p_i=0$ in the three layers. Let $c$ be the number of middle labels at triangle corners, counting multiplicity. The three midpoints hold at most six labels, so $c\ge 2$. We have

$$
\sum_i a_i=2n,\qquad \sum_i x_i=8+c,\qquad \sum_i b_i\ge 11-n .
$$

The last inequality holds because only the site $(1,1,1)$ in the triangle of sum three is interior, and it holds at most two labels. Every side hyperplane satisfies $a_i+x_i+b_i\le9$. At equality the sum of $t$ is divisible by three, so $a_i\equiv x_i\equiv b_i\pmod 3$. Since the three entries are at most four, equality is possible only for the permutations of $(3,3,3)$ and $(4,4,1)$. In particular the entries for the first two layers must agree, because both are at least two. Indeed $a_i\ge n-2$ and $x_i\ge2$ since the other two side counts sum to at most eight.

## A direct count

The following argument works whether or not all corners are occupied.

**Six on the first layer.** The sum of the three hyperplane counts is at least $6+19+2=27$. Thus $c=2$ and all three hyperplanes have nine. All $a_i=4$ would force all $x_i=4$, contrary to $\sum_i x_i=10$.

**Five on the first layer.** At least two hyperplanes have nine. The first-layer counts are $3,3,4$. If $c\ge3$ all three hyperplanes must have nine, contradicting $\sum_i x_i\ge11$. Thus $c=2$, each middle midpoint is doubled, and $x_i=a_i$ for all three indices since the sums agree. The two single corners are indexed by the two coordinates with $a_i=3$.

Choose a full side with $a_i=x_i=b_i=3$, which exists as at least two sides are full. Let $j$ be the other index with $a_j=3$. On this side the $p_j$ sums from $A$ and $X$ are 2 and 4. The three labels from $B$ therefore have $p_j$ sum divisible by three. Without a corner they could take only the values 1 and 2, each at most twice, giving a sum of 4 or 5. Thus $B$ contains a corner. This raises $\sum_i b_i$ to at least seven, so all sides are full and $B$ has exactly one corner label. Each side of type $(3,3,3)$ requires that corner, so it lies at their intersection. On the remaining side of type $(4,4,1)$ either of the two other coordinates again has sum $2+4=6$ over the first two layers. The sole label from $B$ must be a corner on this side too, a contradiction.

**Four on the first layer.** The first-layer counts are $2,2,4$ or $2,3,3$. A side with $a_i=2$ cannot be full, so $7\le\sum_i b_i\le8$. There are nine labels on $B$. Denote by $d_i,h_i$ the counts there with $p_i=2,3$, respectively. Divisibility on this nine and the cap of four at level one give

$$
d_i+2h_i\equiv b_i\pmod3,\qquad b_i+d_i+h_i\ge5 .
$$

If $\sum_i b_i=7$ then $B$ has two labels at the interior site and no corners. Thus $h_i=0$ and $0\le d_i\le4$. The conditions exclude $b_i=0,2$. The only possible counts are $1,3,3$, forcing $d_i=4,3,3$, impossible since a label has at most one coordinate equal to two.

If $\sum_i b_i=8$ then $c=2$ and the total deficit from 27 is one. Thus the first-layer counts are $2,3,3$ with both threes on full sides, and the $b_i$ are $2,3,3$ in that order. There is at most one corner in $B$. The index with $b_i=2$ requires $h_i=1$ by the previous conditions, forcing $d_i=3$. Both other indices give $d_i=3$ as well. This leaves no room for the corner, again impossible.

## Independent finite check of the missing-corner case

The [standard-library replay](missing_corners.py) enumerates site multisets for each layer with the stated multiplicity and level bounds. It keeps all missing-corner middle tables, tests divisibility on the size-nine outer layer, then checks the three side hyperplanes and all four coordinate sums $t,p_0,p_1,p_2$ whenever a side has nine labels. Run from this directory with Python 3.10 or later.

~~~sh
python3 -B missing_corners.py
~~~

| First layer | First tables | Middle tables | Last tables | Triples checked | Survivors |
|---:|---:|---:|---:|---:|---:|
| 4 | 6 | 15 | 242 | 21,780 | 0 |
| 5 | 3 | 15 | 3,126 | 140,670 | 0 |
| 6 | 1 | 15 | 3,267 | 49,005 | 0 |

The [replay log](missing_corners.log) covers 211,455 triples. This is a written proof and an integer computation. Neither has been formalized in Lean.
