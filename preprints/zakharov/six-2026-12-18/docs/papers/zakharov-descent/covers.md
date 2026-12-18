# Covering the projection by hollow subsets

[Stabilization](README.md) · [Height construction with marked centers](translated.md) · [Restrictions on full sites](global.md)

Here a set of **sites** uses one copy of each distinct rational projected point. Call a subset hollow if there is no agreement on those coordinates between a positive average and a signed integer average of mass one supported on the same two or more sites. The following tests need no marked centers, independent corners, or restrictions on the means or on the intersections of supports. They require no initial lift.

## Three sets for two coordinates

**Theorem.** Take any three hollow subsets $U_1,U_2,U_3$ of the sites. Each site $v$ can be given the following number of labels in one simultaneous rational hollow lift by two more coordinates.

| Number of the $U_i$ containing $v$ | Available labels |
|---:|---:|
| 0 | 0 |
| 1 | 1 |
| 2 | 3 |
| 3 | 4 |

Any lower populations work as well. In particular, if every site carries at most three labels and the sites can be colored in three colors with every two-color union hollow, then a rational lift exists.

**Proof.** Write $e_i$ for the unit vectors in three dimensions. Use nonnegative integer triples of sum two for heights, omitting their redundant last coordinate. At a site require the $i$th height entry positive whenever the site is **absent** from $U_i$. For one required positive entry this leaves a unit triangle of three points. For two it leaves a single point. For no required entries take the four points
$$
2e_1,\quad e_1+e_2,\quad e_1+e_3,\quad e_2+e_3 ,
$$
an affine unit square. All these individual sets are hollow.

In any putative mixed-site comparison, the mean of the height coordinates is integral and nonnegative with sum two. Some entry $i$ is zero. Positivity forces all participating sites into $U_i$. Aggregating by site contradicts hollowness of $U_i$. For the coloring corollary, let $U_i$ omit color $i$. $\square$

This is also a size test. One may change all the prescribed populations when only a configuration of the same total size is needed. With $j(v)$ denoting the number of sets containing a site, the constructed size is
$$
\sum_i|U_i|+\#\{v:j(v)\ge2\}.
$$
As a result **any three rational hollow sets** of affine dimension at most $h$ in a common $h$-space give this lower bound on $L(h+2)$. If every site lies in exactly two of them the bound equals $3\sum_i|U_i|/2$.

## A test with no reference to the geometry of a mean

Take all inclusion-minimal sets of two or more **distinct sites** supporting a projected comparison. For each one, check that every one of the three $U_i$ omits at least one of its sites. This is equivalent to the hollowness requirement. In particular this test allows a projected mean which is not itself a site. For a finite implementation, replace the sites by coordinates in their generated lattice and test the finitely many integral points in the bounding box. Test signed membership on each subset by integer linear equations and strict positive membership by rational linear feasibility.

For the three-color corollary, each minimal set must see all three colors. One can require this even when the original labels are all algebraic, since the criterion depends only on the rational projection. It does not follow automatically from admissibility.


### An unoccupied mean with many interacting comparisons

Let $G$ be any simple graph with a proper vertex coloring in $\mathbb F_2^2$ (four colors), and take the rational sites
$$
\{e_u-e_v,\ e_v-e_u:\ uv\text{ is an edge of }G\}.
$$
Color either orientation by the sum of the endpoint colors, one of the three nonzero elements. A union of two colors is hollow. Indeed an integral mean other than zero in this convex hull must be a site, since its coordinate sum is zero and its positive part has sum at most one. Each site is extreme, by maximizing the difference between the two indicated coordinates. A signed mean of zero on two colors is impossible. The linear functional over $\mathbb F_2$ taking both of those colors to one exists by independence. Apply it to the vertex colors to give coefficients of an integer row modulo two. This row reads one modulo two on all chosen sites, so any signed mean has odd reading.

Consequently all sites may be tripled at once. In $K_4$ the origin is a positive and signed mean on the whole set. For a signed representation subtract the zero sum on an opposite pair from the zero sum on a directed triangle. The positive representation is uniform. The same construction works on every triangle with both orientations present, so these comparisons can overlap. The origin is absent. To place this example on a proper face of a hollow projection, take the product with the binary segment. Comparisons must stay on a single level and both levels have the same coloring.

For the opposite limitation, take the vertices and edge midpoints of a tetrahedron, each tripled. Use barycentric positions of sum two. A mixed comparison projects to a midpoint and is confined to that edge, using both corners and the midpoint. This array has a rational hollow lift by [the translation test](translated.md). But a three-coloring as above would require different colors at every pair of tetrahedral vertices. Thus even existence of a rational lift does not imply success of the cover criterion.


## Any number of free coordinates

Let $e\ge1$ and take $e+1$ hollow subsets $U_i$. At a site in exactly $j\ge1$ subsets one can fit
$$
\sum_{s=0}^{j-1}\binom es
$$
labels with $e$ free coordinates. Use the nonnegative integral heights of sum $e$ in $e+1$ entries, with a compulsory one in each coordinate for a missing set. The residual sum is $j-1$. In the first $e$ entries of the residual vector take arbitrary zeros and ones with at most $j-1$ ones, filling the remaining sum in the last entry. This is a translated subset of a binary cube when the last coordinate is dropped, hence hollow. Every mixed comparison forces some entry of its height mean to vanish. The same argument puts the whole support in one of the hollow sets. For $j=0$ use no labels.
