# Paying for four exact-pair sites by binary color capacity

**Result at 122 old vertices, 16 December 2026.** The noncollinear four-site exact-pair families can all be included in the two-palette argument when the remaining binary colors are priced by $6s-21$. The payment uses the surplus above that tangent. The coefficient $W$ can be anywhere in $[9/2,5]$, including $24/5$ and $33/7$. No new restriction on the number of exceptional pairs is required.

This is a written argument with a small exhaustive integer calculation. It uses the three-flat cap nine, the plane cap four, [the combined-family result](../FIVE.md) and the two palette constructions of [the weighted note](../weighted/stronger-weights.md), Sections 1 and 3. The statement concerns the contribution of these exact-pair families. The [combined argument](../BOUND121.md) gives the separate private-family estimates.

## 1. The surplus that can be spent

Call an unordered pair AB exceptional here if its exact nonvertex lattice sites are a noncollinear set of size four. By the combined-family result, the sites $q_1,\ldots,q_4$ are affinely independent. Each of A and B has exactly one private site. The face $F=A\cap B$ has dimension three, since the carriers are distinct maximal marked faces and four affinely independent sites lie in F. Every lattice point in its relative interior is an exact AB site. An additional carrier containing such a point would contain all of F.

Use $s$ for the number of old vertices in a binary color and put

$$
 R(s)=\binom{s}{2}-6s+21.
$$

This is nonnegative at every nonnegative integer s. The four binary colors of the $q_i$ are distinct because a same-color midpoint would be a fifth exact site. None is a private color. Indeed the midpoint with a private site of that color must be private on one of A or B, giving a second private site on that carrier. Here and below a midpoint of two distinct lattice points of the same binary color is a lattice nonvertex and so has nonempty carrier pattern.

Fix a color used at a site of an exceptional pair. The exceptional pairs using that color intersect pairwise by the midpoint rule. At most two can share a common carrier, since the midpoints of three distinct sites taken two at a time would give three distinct private sites of that carrier. Thus the multiplicity $k$ of this color among exceptional pairs is 1, 2 or 3, the last case a triangle.

For the site $q_i$ on AB let $m_i$ count the old vertices among $2q_j-q_i$, $j\ne i$. These are exactly the old vertices of its color in F. Indeed taking the midpoint with $q_i$ gives one of the other three sites. An old vertex of this color outside F must belong to exactly one of A and B, and taking its midpoint with $q_i$ then gives the corresponding unique private site. There is room for at most one such vertex on each side.

If another pair AC uses this color, the private midpoint on A is already determined by $q_i$ and the site on AC. No old vertex of this color can belong to A without B, since reflecting $q_i$ through that midpoint gives the site on AC. In a triangle of three pairs both sides are blocked. Thus for each occurrence of the color,

$$
 s\le m_i+3-k,\qquad \frac{R(s)}{k}\ge7-2m_i.
$$

The second inequality follows by checking $m_i=0,1,2,3$ at the upper bound on s, since $R$ decreases up to 5. With $m=\sum_i m_i$, each exceptional family can therefore use **at least $28-2m$** of the binary surplus. Summing consumes no color twice. The extension points are all distinct by affine independence. Each triangle of three sites permits at most four old extensions by the plane cap, and each extension occurs in two triangles. Consequently $m\le8$. Section 3 improves this to four when all six conflicts occur.

## 2. What the trisection count needs

Put $u_{ij}=2q_i-q_j$ and let e count unordered pairs ij for which **both** $u_{ij}$ and $u_{ji}$ lie in the hull. They necessarily lie in F by exposure. Each collision of distinct points with the same raw ternary residue and exact common pattern AB supplies two of the sites as its ordinary trisections. Reversing trisection recovers this unique unordered pair of endpoints. Thus e is an upper bound on the number of splits. A site itself cannot be an endpoint of such a collision, since that would give three collinear sites. Its rank-one collisions are also impossible since A and B have unique private sites.

Write d for the number of active sites, meaning sites which are midpoints of old pairs, and h for the total number of these pairs. In the full lattice palette and the admissible palette the net AB contributions can be taken to be

$$
 w=4-e,\qquad v=4-\min\left(e,\binom{4-d}{2}\right).
$$

For the second bound neither endpoint can be a low-rank reserved marker, since an endpoint must be on both carriers and cannot itself be one of the four sites. Thus both endpoints in that palette are admissible. Their ordinary trisections are admissible too and hence inactive by the odd-denominator argument. Each split isolates a point on A and B, so the same accounting applies to the outside-carrier counts. These lower bounds may be negative.

For $d=1$ we have $h\le4$ by the nine-point cap. For $d\ge2$, the pairs at any two centers form paths on at most four vertices. Reflections alternate along a path, so every other vertex advances by a fixed nonzero displacement. This precludes cycles and a fifth vertex by the line cap. Thus at most six edges occur on nine old vertices for two centers. Summing over center pairs gives $h\le3d$.

For M carriers the term provided by this family after averaging and multiplying by W is

$$
 P_{AB}=(2-2/M)\bigl(3w+(W-3)v\bigr).
$$

We need $h-P_{AB}$ to be at most the assigned surplus. The following bounds use only $0\le2-2/M\le2$.

| Case | $d=0$ | $d=1$ | $d=2$ | $d=3,4$ | Guaranteed surplus |
|---|---:|---:|---:|---:|---:|
| $e\le5$ | 10 | 7 | 6 | 12 | 12 |
| $e=6$ | 20 | 13 | 9 | 12 | 20 |

For instance the last row at $d=0$ has $w=v=-2$, costing at most $4W\le20$. At $d=2$ it has $w=-2,v\ge3$, costing at most three beyond the six pairs. This is why the naive split count fails and why a sharper geometric bound is needed only for the complete conflict graph.

Let $H_0$ be the high-rank midpoint count, $h_{AB}$ the exact-pair counts, and $P_{AB}$ the pair contributions. In the combined argument the inequality from this note is

$$
 \sum_{AB\ {\rm exceptional}}(h_{AB}-P_{AB})
 \le \sum_{\text{remaining binary colors}} R(s).
$$

The right side has to be retained when passing from the true binary pair counts to their lower bound. It cannot be spent again on another family. If the other exact pairs pay for themselves, the palette bound on $H_0+\sum P_{AB}$ now suffices for a comparison against the tangent lower bound $6s-21$ summed over the remaining colors, with the usual separate charge for private midpoints.

## 3. Geometry when every conflict occurs

Assume $e=6$. We show that **at most four of the twelve points $u_{ij}$ can be old vertices**. Use barycentric coordinates of the four sites, so $q_i=e_i$ and coordinates sum to one. Every $q_i$ is interior to F. A supporting form maximizing there would have to maximize at every $q_j$, since $q_i$ lies strictly between $u_{ij}$ and $u_{ji}$. This would force the form to be constant on F.

### The lattice coordinates are integral

In the saturated lattice of the affine span of F, take fractional parts of the four barycentric coordinates. Their residues form a finite subgroup of the four-dimensional torus because the vertices of the coordinate simplex are integral and it has full dimension. A nonzero residue cannot have fractional parts summing to one. That would be a further lattice point in the simplex, necessarily exact AB. Applying the same argument to its negative shows that every nonzero residue has four positive entries summing to two. In particular projection to any coordinate is injective on the group.

If the group has order $D>1$, fix j and choose fractional parts f with $f_j=1-1/D$. Every other entry is at least $1/D$. Choose distinct i and k different from j. The lattice point $f-e_j$ is obtained by giving weight $1/(2D)$ to each of $u_{ij},u_{kj}$, weight $f_i-1/D$ and $f_k-1/D$ to $q_i,q_k$, and the original remaining entry to the fourth site. These weights sum to one and include a positive weight on an interior point. This gives a further interior lattice point of F with negative j coordinate, impossible. Therefore all lattice coordinates are integral.

### The list of possible old vertices

For distinct i, j, k, the point $e_i+e_k-e_j$ is the midpoint of $u_{ij},u_{kj}$. It is a lattice nonvertex distinct from the four sites, hence on the boundary of F. Choose a supporting affine form nonnegative on F and vanishing there. Both ends have value zero. The values at $e_i,e_k,e_j$ are therefore proportional to $1,1,2$, with positive factor since the sites are interior. Scale this factor to one. If l is the remaining index, the value at $e_l$ is between one and two by evaluating at $u_{lj},u_{il}$. Thus, for every $l\ne j$, there is a bound on F of the form

$$
 1+x_j+\gamma_{jl} x_l\ge0,\qquad 0\le\gamma_{jl}\le1.
$$

If $x_j=-n\le-2$, all three other coordinates are at least $n-1$, while their sum is $n+1$. This forces $n=2$ and the point $b_j$ with coordinate $-2$ at j and ones elsewhere. Otherwise the coordinates are all at least $-1$ and at most 4. The four sites and the twelve displayed midpoints cannot be old. This leaves 44 candidate vertices including the four $b_j$.

### Cover each of the four triples of endpoints

For each j separately consider the three targets $u_{ij}$ with $i\ne j$.

* If $b_j$ is absent among the old vertices, F satisfies $x_j\ge-1$. Its face with $x_j=-1$ contains the three noncollinear targets, hence has three or four old vertices by the plane cap. They have no collinear triple. Enumerate every such subset of candidates in that plane containing the three targets in its convex hull. Projection onto any two of the other coordinates identifies the plane with ordinary two-space, and signed areas test all supporting edges. Forbid all omitted candidates in the plane and $b_j$.
* If $b_j$ is an old vertex then every $\gamma_{jl}=1$ by evaluation there. Fix i. The two equations $x_j+x_k=x_j+x_l=-1$ for the remaining k,l cut out an exposed line segment containing both $b_j$ and $u_{ij}$. On that line the coordinates in order i,j,k,l are $(3+t,t,-1-t,-1-t)$. The old endpoint beyond or at $u_{ij}$ must have integral $t=-1$ or $0$. Indeed $t\ge1$ would require two coordinates at most $-2$. Choose either endpoint for each i, and forbid the unused choices and points violating the three inequalities. The unused choice at $t=-1$ would be interior to the segment if $t=0$ is chosen. If $t=-1$ is chosen, the other choice is outside F.

These options record only necessary conditions. Each includes every old target for its index j. A tuple of four options is discarded only if a required point in one is forbidden in another. If at least five targets are old, at least five must therefore be present in the union of the four required sets.

### Integer contradiction

For every surviving tuple with five or more targets the [integer enumeration](check_tetra.py) finds one of the identities

$$
 q_i+x=y+z,\qquad q_i+x+x'=y+z+z'
$$

with all letters other than $q_i$ old required vertices, repetitions allowed. This makes $q_i$ an integral affine combination of old vertices of F. Since it is a rational interior point of F, it is also a strictly positive rational combination of **all** old vertices of F. For the latter claim, first subtract a sufficiently small positive rational multiple of the uniform average, rescale and use a rational simplex representation of the resulting point. The signed expression may assign zero to any unused vertices. These two expressions violate the unit property.

The [replay](check_tetra.log) used 600 options per index. Of 121,592 compatible tuples, 58,216 had at least five required targets. All 58,216 supplied a certificate, in 57,564 cases with one old label on the left and 652 with two. This proves $m\le4$ as used in the table. No classification of all possible three-dimensional unit polytopes is needed.

## 4. Replay and scope

Run `python3 -B check_tetra.py` in this directory. The calculation uses the standard library and exact integers. The geometric argument and the binary accounting are written proofs with a finite sublemma. They have not been formalized in Lean. In particular this estimate leaves open the cost of a private four- or five-site family and does not justify substituting a different tangent without rechecking the surplus.
