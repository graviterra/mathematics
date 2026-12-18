# Excluding spatial models 6, 9 and 12 and bounding model 3

The [cube argument](cube3.md) now excludes model 3 entirely using middle-nine.

[Spatial setup and model numbering](spatial.md) · [Tetrahedral argument](tetrahedron.md) · [Two-coordinate deficit theorem](global.md#a-full-site-as-a-prescribed-mean)

**Theorem.** Under the assumptions of the spatial note, the full rational projection of a six-dimensional counterexample cannot be contained in model 6, 9 or 12. In model 3, the cube with face centers, it carries at most **105** labels. The conclusions use the [written middle-nine input](tetrahedron.md#two-tests-on-lines). These are written proofs without new Lean verification.

We use $K=\overline{\mathbb Q}$, projected positions $p$, heights $u\in K^3$, populations $n_i$ and the bounds
$$
N\ge\max(97,2Y+1),\qquad Y\ge2X,\qquad X=L(4),\qquad Y=L(5).
$$
On a restriction, its deficiency is the excess of the affine dimension over the dimension of its full rational projection. Call it terminal if the deficiency is at most one. We use [simultaneous specialization](triangle.md#rational-specialization-and-supports) for any finite list of selected sets. On a terminal set it retains all rational rows even on every subset. The required hypothesis is that the selected coefficient spaces are rational in a single height basis.

## Model 6. Three lines and five facets

In site order the coordinates are
$$
\begin{array}{c|rrrrrrr}
i&0&1&2&3&4&5&6\\\hline
p_i&(0,0,0)&(1,0,0)&(1,0,1)&(1,0,2)&(1,0,3)&(1,1,0)&(1,1,1)\\
i&7&8&9&10&11&12&13\\\hline
p_i&(2,0,0)&(2,1,0)&(2,1,1)&(2,2,0)&(2,2,1)&(2,3,0)&(3,3,0).
\end{array}
$$
The following sets list site indices. Use the same letters for their associated restrictions.
$$
\begin{array}{c|l}
A&0,5,10,13\\
B&7,8,10,12\\
C&1,2,3,4\\ \hline
D\ (z=0)&0,1,5,7,8,10,12,13\\
E\ (y=0)&0,1,2,3,4,7\\
F_6&0,4,6,12\\
F_9&4,7,9,13\\
F_{11}&4,11,12,13
\end{array}
$$
Here $A,B,C$ are lines and the last five rows are the facets. In each $F_j$ the point $p_j$ is the centroid of the other three points. Every comparison on the projection is confined to a facet. Indeed a signed projected mean is integral and all integral points in the model are on the boundary. This can also be checked directly using $0\le x,y,z\le3$ and the five facet inequalities
$$
z,y\ge0,\qquad 3x-2y-z\ge0,\qquad 6-3x+y-z\ge0,\qquad 3-y-z\ge0.
$$

Put $r=27-n_6-n_9-n_{11}$ and $d=3X+27-N$. The three lines and three centroids cover the model, with site 10 counted twice. Therefore
$$
d=(X-|A|)+(X-|B|)+(X-|C|)+r+n_{10}.
$$
All terms are nonnegative. Since $N\ge\max(97,4X+1)$ we have $24\le X\le26$ and $d\le2$. In particular
$$
\begin{aligned}
n_0+n_5+n_{13},\quad n_7+n_8+n_{12}
  &\ \ge X-d+r\ge22+r,\\
n_2+n_3+n_4&=N-|D|-27+r\ge (N+1)/2-27+r\ge22+r.
\end{aligned}
$$
Each of these nine sites carries at least $4+r$, since the site cap is nine. Also $n_3\le8$ by the middle-nine test on $(2,3,4)$, since $n_3=9$ would give $n_2+n_4\ge13$. Thus $n_4\ge5+r$. Every centroid carries at least seven.

## Terminal restrictions and binary levels

We first record a useful general test. Suppose a planar restriction has sites on both sides of a line $H$ carrying at least 19 labels, and the within-site differences at a point of $H$ span $K^3$. Then the planar restriction is terminal.

Indeed its lifted affine rank is five. If its deficiency were at least two, its full rational projection would have rank two or three, with at most one extra row over the plane. The labels above $H$ project to an affine space of dimension one or two respectively, spanning the entire inverse image of $H$ in this projection. In rank three this follows because the extra row is nonconstant on the given site. Their projected hull has no interior lattice point in their generated affine lattice. Such a point would be interior to the entire projected hull, since a supporting functional there would be constant along the inverse image of $H$ and there are labels on both sides. This would contradict admissibility. The [bound for a specified hollow projection of rank one or two](triangle.md#algebraic-formulation) in lifted affine dimension at most four gives at most 18 labels on $H$, a contradiction.

**Stronger version.** At 21 labels on $H$ the entire planar restriction is rational. Otherwise its full rational projection has dimension at most four, with at most two extra rows. The same argument makes the section a specified hollow projection of rank at most three, costing at most 20 by the [rank-three part of the same input](triangle.md#algebraic-formulation). Both versions only need height rank three on projected relations of $H$, which already follows at ten labels by the cap nine in affine dimension three. In particular the two large facets used in each of models 6 and 9 are rational. The arguments there use just the weaker version.

Apply this test to $D$ using $A$ and to $E$ using $C$. The opposite sides are witnessed by sites 7 and 12 for the first test and sites 0 and 7 for the second. Each line has at least 22 labels and contains a site of size at least five, which suffices for spanning by the planar cap four. Thus $D,E$ are terminal.

Each $F_j$ has lifted rank five and admits a projected comparison on all its labels by using the centroid. Hence its deficiency is at most two. A nonterminal $F_j$ has just one extra rational reading $s$ modulo the base. Scale it so the image of integral base relations under $s$ is $\mathbb Z$. The center has a positive integral range in $s$, since its heights span three dimensions. This range is at most one. Indeed the open interval of readings obtainable at the centroid using all labels positively avoids the signed coset of $\mathbb Z$, and its closure contains the center range by taking the total weight on the corners to zero. Each center level has at most four labels because it lies in a height plane. Thus $n_j\le8$.

If any $F_j$ is nonterminal then $r\ge1$, so each of its corners also has at least five labels. The [binary reading argument](fibers.md#the-binary-reading) now applies with three heights. For any positive site weights representing the centroid, the interval of attainable readings has length at most one and all site widths are positive integers. Consequently each width is one and the weighted sum of minima belongs to the signed coset. By continuity this sum is constant as the center weight varies, so the center minimum is the mean of the three corner minima. Subtract the affine row of minima to make $s$ binary throughout, with both levels at every site.

Both level sets are terminal. Each has the centroid comparison on its projection, and after fixing $s$ only two free heights remain. If $n_j=8$, each level has four labels at the centroid. On either level the three corners together carry at most nine labels. With a singleton corner this follows from the planar cap four. Otherwise it is the [deficit of at least three for a full center](global.md#a-full-site-as-a-prescribed-mean) applied to this centroid with two free heights. Thus the corner total in $F_j$ is at most 18.

There can be at most one nonterminal $F_j$. Two would require $r=2$ and both centers of size eight. But then each has at least $6+6+7=19$ corner labels. We will also use the following consequence when one $F_j$ is nonterminal.

> On each of its two levels some corner carries at least three labels.

If $r=2$, site 4 alone suffices since $n_4\ge7$ and at most four are on the opposite level. If $r=1$, the center has eight and there are at least $5+5+6=16$ corner labels. At most nine are on the opposite level, leaving at least seven.

## Comparing the coefficient spaces

For any restriction $J$ write $V_J$ for its evaluation row space including constants, $B_J=V_J\cap\mathbb Q^J$ and
$$
C_J=\{c\in(K^3)^*:c\,u|_J\in K B_J\}.
$$
Here $C_J$ has codimension equal to the deficiency. When the heights have rank three on rational base relations, in particular on sets containing a site of size at least five, use also
$$
G_J=\{c\in(K^3)^*:c\,u+f(p)\text{ is rational on }J
\text{ for some affine }f\text{ over } K\}.
$$
As in the [tetrahedral argument](tetrahedron.md#why-the-terminal-restrictions-fit-together), $G_J$ is a rational vector space whose rational basis is a $K$-basis of $C_J$. One sees this by evaluating on rational relations of the base. Evaluation is injective on height covectors by the rank assumption, and rational-valued outputs have the same rank over $\mathbb Q$ and $K$.

The three lines have at least 21 labels, hence are rational by [the heavy-line result](spatial.md#rationality-from-lines). Write $W_A=G_A,W_B=G_B,W_C=G_C$. Each is a rational vector space of dimension three with a basis independent over $K$. If a restriction meets such a line in a whole site with at least five labels, its $G_J$ is contained in the corresponding $W$. Indeed rationality on three independent differences at that site characterizes $W$, since every rational combination of heights on base relations of the line has rational coordinates in those differences.

We have $G_D\subseteq W_A\cap W_B$. All of $E,F_6,F_9,F_{11}$ meet $C$ at the large site 4. The other two corner sites of interest in these four restrictions respectively are
$$
(0,7),\quad(0,12),\quad(13,7),\quad(13,12).
$$
At most one of $0,13$ can have size below five, and likewise at most one of $7,12$. Thus at least one pair has both sites of size at least five. If one of the four restrictions is nonterminal, every pair has both sites of size at least five by $r\ge1$. In particular there is a terminal restriction meeting all three lines at large sites. Consequently
$$
W=W_A\cap W_B\cap W_C,\qquad \dim_{\mathbb Q}W\ge2.
$$

**Coincident frames.** Suppose $\dim_{\mathbb Q}W=3$. Use a basis of $W$ as the height coordinates. All five facet coefficient spaces are rational. If $F_j$ is nonterminal, also select its two levels. On each level a corner has at least three labels. Two differences there are independent by [noncollinearity](fibers.md#the-binary-reading) and are rational in this frame. The annihilator of these two differences is precisely the line of the binary height covector, which lies in the coefficient space of the level. If the latter space is a plane, take an extra rational row on the level. Its covector takes rational values on the two differences and can be changed by a multiple of the binary covector to have rational coordinates, by solving two independent rational equations. This rationalizes the level plane. A full coefficient space requires no condition.

**Distinct frames, all facets terminal.** Now $\dim_{\mathbb Q}W=2$. If $W_A\ne W_B$, their intersection equals $W$. Hence even $G_D$ is contained in $W_C$, and a basis of $W_C$ suffices. If $W_A=W_B$, every one of $E,F_6,F_9,F_{11}$ meeting at least one of the displayed pair of sites at size five or more has $G_J=W$. At most one of those pairs fails this test. Counting $D$, there are at most three distinct proper planes to normalize. Any three planes in three dimensions admit a common rational basis, by sending their independent normal lines to coordinate axes and rescaling if a third normal depends on the first two.

**Distinct frames, one nonterminal facet.** Again $\dim_{\mathbb Q}W=2$. Let $F_j$ be nonterminal. Then all displayed pairs consist of large sites. Thus $G_E=W$, both other centroid facets also have rational space $W$, and $G_{F_j}$ is a rational line inside $W$. Write $\ell$ for a generator and $\Lambda=K\ell$. Both level coefficient spaces contain $\Lambda$.

We claim that $C_D$ cannot contain $\Lambda$. Otherwise $\ell\in G_D$, because $\ell\in W_A$ and a rational basis of $G_D$ extends to a rational basis of $W_A$ independent over $K$. This puts $\ell$ in all five $G_J$. Modulo $\mathbb Q$ the values of $\ell u$ are affine functions of the projection on each facet. Those on $D,E$ agree at sites 0 and 7, hence on the common line, and extend to one affine function on the whole three-dimensional base. This function agrees on all three corners of each $F_i$, hence on its centroid too. Lifting the affine function from $K/\mathbb Q$ to $K$ and subtracting gives an extra global rational row, contradicting the stipulated full rational projection.

Thus $C_D$ is a plane transverse to $\Lambda$. Besides it the only proper planes to normalize are $K W$ and at most two level planes, all containing $\Lambda$. Take $\ell$ as the first basis vector and use $C_D$ as a complement. In that complement there are at most three lines of intersection to normalize. Two distinct lines give axes and rescaling makes a possible third the diagonal. This makes all selected spaces rational, including $\Lambda$.

In each case specialize the five facets and the two levels if needed. Any prospective comparison is confined to a facet. In the nonterminal facet the retained binary row forces a single level, since the signed value is integral. Thus every comparison lies in a terminal selected set and is excluded. The resulting rational admissible tuple of size $N>L(6)$ is impossible. $\square$

## Model 9. Two lines and four facets

Restart the site numbering with model 9, whose coordinates are
$$
\begin{array}{c|rrrrrrr}
i&0&1&2&3&4&5&6\\\hline
p_i&(0,0,0)&(1,0,0)&(1,0,1)&(1,1,0)&(1,1,1)&(1,2,0)&(1,3,0)\\
i&7&8&9&10&11&12&13\\\hline
p_i&(2,0,0)&(2,0,1)&(2,0,2)&(2,0,3)&(2,1,0)&(2,1,1)&(3,0,0).
\end{array}
$$
The two large facets $D,E$ have $y=0,z=0$ respectively. The other two facets have site lists $(0,4,6,10)$ and $(6,10,12,13)$ with centroids 4 and 12. The facet inequalities are
$$
y,z\ge0,\qquad y+2z\le3x,\qquad 2y+z\le9-3x.
$$
Again every integral point is on a facet. Put
$$
A=(1,3,5,6),\qquad B=(7,8,9,10),\qquad
r=18-n_4-n_{12},\qquad a=9-n_2,\qquad b=9-n_{11}.
$$
The following bounds follow from counting outside $D$, outside $E$, and then outside $A\cup B$.
$$
\begin{aligned}
n_3+n_5+n_6&\ge N-Y-27+b+r\ge22+b+r,\\
n_8+n_9+n_{10}&\ge N-Y-27+a+r\ge22+a+r,\\
n_0+n_{13}&\ge N-2X-36+a+b+r\ge13+a+b+r.
\end{aligned}
$$
In particular $a+r,b+r\le2$. The lines $A,B$ are heavy. The middle-nine test on $(3,5,6)$ and $(8,9,10)$ gives $n_5,n_9\le8$. Thus $n_6\ge5+b+r$ and $n_{10}\ge5+a+r$. Sites 0 and 13 are occupied and straddle each of the lines $A,B$ in the respective facets $E,D$. Both facets are therefore terminal by the [line test above](#terminal-restrictions-and-binary-levels).

If a centroid facet is nonterminal, its center has at most eight labels by the center range argument, so $r\ge1$. Suppose $a=0$. The middle-nine test on $(0,2,9)$ gives
$$
10\ge n_0+n_9\ge (4+b+r)+(4+r).
$$
This forces $b=0$ and $r=1$. But $a=b=0$ is impossible. The two tests on $(0,2,9)$ and $(5,11,13)$ would give
$$
20\ge n_0+n_{13}+n_5+n_9\ge 13+4+4.
$$
The symmetric argument rules out $b=0$. Consequently $a=b=r=1$. Sites $0,13,6,10$ now each have at least seven labels. The nonterminal facet has center size eight and at least 21 corner labels, contradicting the bound of 18 from its two binary levels.

All four facets are terminal. Form the rational spaces $W_A,W_B$ of the two heavy lines as above. We have $G_E\subseteq W_A$ and $G_D\subseteq W_B$. Both centroid facets meet both lines at the large sites 6 and 10. Their rational spaces are therefore contained in $W_A\cap W_B$. If $W_A=W_B$, a basis of this space normalizes all four coefficient spaces. Otherwise the intersection has dimension exactly two by terminality, and both centroid coefficient planes coincide. There are then at most three distinct proper planes. Simultaneous specialization again gives a rational admissible tuple of impossible size. $\square$

## Model 3. The cube has at most 105 labels

Use [the cube coordinates and diagonal indexing](spatial.md#model-3-admits-at-most-112-labels) and suppose $N\ge106$. The eight vertices are colored red and blue, with opposite vertices given the same index in $\{1,2,3,4\}$. Face $ij$ has red diagonal $ij$ and blue diagonal $kl$ for the complementary pair $kl$. Its fifth site is its center. All integral points of the model are the vertices and face centers. A comparison involving multiple sites requires a face center and at least one of its complete opposite pairs of vertices. Indeed the center is a half-integral point in abstract unit cube coordinates, so it has no signed representation on the vertices alone. In a positive representation the coefficients on each pair are equal.

On each face with an occupied center and at least one complete occupied pair, select the center and all complete occupied pairs. Call this its *selected support*. Such a support is active, meaning there is a projected comparison using all its labels. Every comparison on several sites is covered by one of these sets. A site included in none can be treated separately, using any rational hollow configuration in three dimensions of the required size at most nine.

### Centers of size nine

Take vertex deficits from nine. Every center of size nine requires a total of at least eight deficits on each of its two opposite pairs by the middle-nine test. Let $h$ count such centers. The available total of vertex deficits is at most $14+h$ since $N\ge106$.

Opposite faces cannot both have nine centers since their vertices are disjoint. Thus $h\le3$. If $h=3$, the three faces meet at a corner. Their three red pairs form a star and their blue pairs a triangle, or conversely. A star needs at least eight deficits and a triangle needs at least twelve, impossible. One nine is also impossible. For two nines the faces are adjacent, the total of vertex deficits is exactly sixteen and the other four centers have size eight. All deficits lie on the shared edge, eight at each of its ends, as each of the two faces by itself accounts for all sixteen.

In this exceptional case all selected supports are terminal. The two nines cannot have deficiency two by the center range argument. Each other face has a diagonal with populations $9,8,9$, so is terminal by the [line test](#terminal-restrictions-and-binary-levels). The four size-eight centers and six size-nine vertices are joined by heavy diagonals into one component. Indeed in each color the three size-nine vertices are joined by all three pair diagonals, and the two colors meet at the two centers of faces disjoint from the deficient edge. Hence every selected support meets one common heavy-line frame at a large site. Its coefficient space is rational in this frame and simultaneous specialization is impossible by $N>L(6)$.

### The common frame when all selected supports are terminal

Now all centers have size at most eight. Assign deficits $v_i$ at vertices from nine and $c_{ij}$ at centers from eight, with total
$$
\sum v_i+\sum c_{ij}=120-N\le14.
$$
We give an exhaustive small-integer check of the following covering property.

> Join sites of size at least five whenever they belong to the same diagonal of mass at least 21. Some connected component meets every selected support.

Indeed use the following loops. Red and blue vertex deficits are denoted $a_i,b_i$ respectively.

1. Enumerate $a_1\le a_2\le a_3\le a_4$ in $0,\dots,9$, with sum at most seven. Enumerate $b_i$ in $0,\dots,9$, with $\sum b_i\ge\sum a_i$ and $\sum(a_i+b_i)\le14$. If $a_i=a_{i+1}$ require $b_i\le b_{i+1}$. This is valid by exchanging colors and permuting opposite pairs of vertices. No further symmetry reduction is used.
2. Take $0\le c_{ij}\le8$ integral with sum at most $14-\sum(a_i+b_i)$. Compute $N=120-\sum(a_i+b_i)-\sum c_{ij}$. For every $i<j$ with complement $kl$, reject if
   $$
   26-c_{ij}-\min(a_i+a_j,b_k+b_l)>\lfloor(N-1)/4\rfloor.
   $$
   This is the line bound $X\le (N-1)/4$.
3. Initialize each large site as its own component. On each face initialize the support as empty. For each of its two triples of diagonal sites, skip the triple if a population is zero. Otherwise add all three sites to the support, and if their sum is at least 21 merge the components of all large sites in that triple. After the twelve triples, test each component for meeting every nonempty support.

These are the counts after step 2. Each table passed step 3.

| $N$ | 106 | 107 | 108 | 109 | 110 | 111 | 112 | 113 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Tables | 755866 | 415128 | 221477 | 114482 | 57175 | 27485 | 12669 | 5568 |

| $N$ | 114 | 115 | 116 | 117 | 118 | 119 | 120 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Tables | 2320 | 907 | 329 | 108 | 31 | 7 | 1 |

By [transport on heavy lines](spatial.md#rationality-from-lines), height differences on the component are rational in one frame if the component has an edge. For an isolated large site take three independent differences at that site as the frame. Rational evaluation on these three differences suffices for the rationality of all incident coefficient spaces. When every selected support is terminal this gives the contradiction as before.

### A nonterminal face

The population of each face is at least $106-4\cdot9-5\cdot8=30$. Suppose a selected support is nonterminal. It cannot consist of a single complete diagonal, which would then have at least $30-9=21$ labels and be rational. So the support is a whole face, with all four vertices and its center occupied. There is a large site, giving lifted affine rank five. By activity its deficiency is two. Both diagonals have at most 18 labels by the line test. In particular the center population $q$ lies between one and six as the two diagonal counts together are at least $30+q$.

Let $s$ be the extra rational reading, normalized as before so integral base relations have image $\mathbb Z$. Subtract the value at one center label. At the projected center, all signed values form $\mathbb Z$. All possible positive readings using every label occupy a nonempty open interval missing $\mathbb Z$. Its closure contains every center label and both diagonal intervals of possible midpoint readings. Translating again by an integer places them in $[0,1]$. Write $q_0,q_1$ for the center populations at zero and one, interchanging by reflection so $q_0\le q_1$. These sum to $q$ and each is at most four.

At the two vertices on a diagonal, the ranges $w,w'$ of the reading are nonnegative integers with $w+w'\le2$. For the lower extrema $m,m'$ there, $m+m'$ is integral by subtracting one center label from their two labels to get a signed representation of the center. Thus if $w+w'=2$, the interval of midpoint readings is $[0,1]$. If $w+w'=1$, it is one of $[0,1/2]$ and $[1/2,1]$. The two vertex populations together are at least $30-18=12$, ruling out $w=w'=0$.

At an attained endpoint $t\in\{0,1\}$ with $q_t>0$, let $a,b$ be the two extremal vertex counts. They and the center give a three-level array of affine rank at most three. Indeed $s$ is affine on these projected positions since the center value equals the mean of the two extrema. Thus $a+q_t+b\le9$, and equality requires
$$
(a,q_t,b)\in\{(1,4,4),(3,3,3),(4,4,1)\}
$$
by [Kryeziu, Lemma 4.1 (16)](https://arxiv.org/pdf/2612.26343#page=15). The same three patterns apply at a single nine-label vertex with range two by taking its three reading levels.

The following is the complete numerical test. On either diagonal order the two vertices so that $(w,w')$ equals $(0,1),(0,2)$ or $(1,1)$. For equal widths keep both orders. Enumerate the populations at successive integer offsets from the minimum at each vertex. The entries are in $\{1,2,3,4\}$ except that the middle entry for width two may be zero. Reject any vertex over nine, and apply the preceding nine-label patterns at width two. Keep the vertex total between 12 and $18-q$. For widths summing to one, count the two possible choices of the attained endpoint separately. Apply the endpoint tests using the first entries at zero and last entries at one.

Take all unordered pairs with repetition of the resulting diagonal records for the same $(q_0,q_1)$. Require the four vertex counts plus $q$ to total at least 30. The surviving records are counted below, omitting empty rows.

| $(q_0,q_1)$ | Number of pairs | Possible face masses |
|---|---:|---|
| $(0,1)$ | 17 | 30, 31 |
| $(0,2)$ | 6 | 30 |
| $(1,1)$ | 10 | 30 |
| $(0,3)$ | 8 | 30, 31 |
| $(0,4)$ | 6 | 30 |
| $(1,3)$ | 3 | 30 |
| $(3,3)$ | 3 | 30 |

In every surviving pair, for **each** $t$ with $q_t>0$, some diagonal attains $t$ with at least three extremal labels at a vertex of population at least four. To check this along with the table, mark $t$ in a diagonal record if its first entries (for zero) or last entries (for one) satisfy this test at either vertex and the endpoint is attained. The union of the two mark sets always contains the occupied center levels.

Now the rest of the cube has mass at least $106-31=75$ out of capacity 76. Consequently every other face center has at least seven labels and all other selected supports are terminal. The four opposite vertices and all five other centers have total deficit at most one. The two diagonals of the opposite face are heavy, meet at its large center and give a common frame. Every vertex of size at least four in the nonterminal face lies on a heavy diagonal joined to this frame. Indeed its two diagonals leading to the opposite face use disjoint pairs of external sites. At least one pair has populations nine and eight. Thus all height differences at the vertex are rational in this frame, including for a four-label vertex. All other faces have large vertices in the same frame.

Select the nonterminal face and also, for each occupied center level $t$, the labels at that level together with the extremal labels on every diagonal attaining $t$. On each such set $s$ is affine in the projection since the opposite extrema average to $t$. The set is active by combining the center label with the attaining pairs. With only two free rows after fixing $s$, it is terminal. The primary coefficient line is rational in the common frame by evaluation at a large face vertex. Each of the level coefficient spaces is rational in the same frame by the marked vertex, exactly as in the [two-difference argument for model 6](#comparing-the-coefficient-spaces).

Specialize these sets and all other faces. A comparison involving multiple sites on the nonterminal face must have an integral $s$ value, hence an endpoint of $[0,1]$, so is confined to the corresponding terminal set. A comparison confined to the center also has a single level. Vertex comparisons are covered by the other faces. This gives the required contradiction and proves the cube bound. $\square$

## A local bound in affine dimension five

**Claim.** In affine dimension five, a full rational projection of dimension two or three without a nonconstant binary rational reading has population at most
$$
\max(46,X+22).
$$
With two remaining heights, the bounds independent of $X$ in local models 4, 8, 11 and 12 are respectively 46, 46, 47 and 47. In particular only model 10 can exceed 47. The [separate argument for model 10](spatial10.md#a-local-bound-of-50) gives 50 there.

First consider any projection into a doubled triangle, including a full rational projection of rank two. At mass at least 46 each midpoint has at most eight labels, each edge at least 21 and at least two vertices have five or more by the [doubled-triangle count](spatial10.md#rationality-of-the-three-side-facets). Each edge is therefore rational by the lifted rank-four test. In full rank two the three remaining heights have rank three on the differences of any vertex with at least five labels. In full rank three each vertex projects to a line and the two remaining heights have rank two on the projected relations there if its mass is at least five. Otherwise the lifted dimension at that vertex is at most two. Just as in the [second doubled-triangle argument](triangle3.md#a-second-doubled-triangle-costs-at-most-44), the rational frames on the three edges agree by transport across two such vertices. Fix the common frame. Modulo rational values the height readings are affine in the full projection on each edge. Two incident edges extend to one affine function since they agree on the common vertex or, in rank three, at two distinct points spanning its line. Choose a large common vertex for this step. The third edge agrees with this function at both its endpoints, at least one of which is also large. These data span its projected line or plane. Thus all heights are rational after subtraction of one affine function, contradicting the full projection dimension.

For a full rational projection of dimension three we are left with the [bounded models](tetrahedron.md#bounded-models). Each site, line and plane costs $4,9,X$ respectively. The listed covers give at most 44 in models 1,2,3,5,6,7,9. Models 4 and 11 have a plane and five other sites, giving $X+20$. In model 10 the ground, doubled triangle at height one and apex cost $X+18+4$. Model 12 costs $X+9+3\cdot4$ by the ground, one line and three sites. Only model 8 needs further work.

### Local models 4, 11 and 12

Here a local site costs four and a line costs nine. Every projected line with nine labels lifts to affine dimension three. We can therefore apply the [three-position patterns and the integral sum congruence](tetrahedron.md#model-8-within-a-facet) for the position along it. We will also use the following parallel-line test. If a line has nine labels, each equally spaced pair of parallel lines on opposite sides of it carries at most ten in total. The three lines lie in a plane and lift to dimension at most four, so the [middle-nine argument](tetrahedron.md#two-tests-on-lines) applies whenever the outer populations total at least eleven.

In model 4 or 11 start with its [cover](tetrahedron.md#bounded-models) by six singletons, one three-position line and two five-position lines. At population at least 47 the singletons together carry at least twenty. Enumerate their six populations from zero to four, then fill the short line and the two long lines in the order within the cover, requiring equal populations at the common position of the long lines. At each completed line in the model, require mass at most nine. At nine require $144,333$ or $441$ on three positions, and on five positions require the population sum weighted by $0,1,2,3,4$ to be divisible by three. To generate all lines take all positions on each line through two model sites, keeping distinct lists of length at least three. Each model gives fourteen triples and two long lines. During enumeration discard when the assigned mass plus nine per unfilled cover line falls below 47.

| Local model | At 47 | At 48 | Higher | At 47 after parallel-line test | At 48 after parallel-line test |
|---|---:|---:|---:|---:|---:|
| 4 | 120 | 0 | 0 | 0 | 0 |
| 11 | 545 | 8 | 0 | 88 | 0 |

There is no symmetry reduction. For the last two columns, on each line of mass nine with direction $v$ and point $r$, group the model sites $p$ by $v\times(p-r)$. Test the two groups at every nonzero vector and its negative.

In local model 12 use the [site indices and row totals below](#model-12-a-tetrahedron-of-heights-two-three-and-six), now with cap four per position. The parallel-line test gives
$$
T=9\implies A+U\le10,\qquad
U=9\implies T+V\le10,\qquad
|H|=9\implies A+n_2\le10 .
$$
Thus $T=9$ gives at most $19+4+9+12=44$. With $T\le8$ we have $T+U+V\le20$, so $|H|=9$ gives at most $19+20+8=47$.

Otherwise $A+T+|H|\le25$. We claim $n_2+n_4+n_{10}+U\le18$. This follows from $U\le9$ if $n_2\le1$, and from summing the line bounds on $(2,4,5),(2,10,15)$ and using $n_{11}\le4$ if $n_2=4$. If $n_2=2$, neither line can carry nine by the triple patterns. If $n_2=3$, at most one can carry nine unless both have pattern $333$, in which case $n_5=n_{15}=3$ implies $n_{11}\le3$. Summing the two line bounds again proves the claim in each case. Adding $V\le4$ yields 47.

### A facet of at most twenty in the local tetrahedron

Suppose a full rank-three projection lies in the twenty sites of $3\Delta_3$ with total population at least 47. As usual a facet of mass at least 21 is rational and one with at least 19 is terminal. The following finite test uses only three- and four-position lines.

* On each of the six tetrahedral edges and each of the twelve inner lines allow total at most nine. At nine use the [three- and four-position patterns](tetrahedron.md#model-8-within-a-facet). Apply the three-position test also on three consecutive positions of an outer edge when used below.
* If an inner line has mass nine, the four sites of value zero and the two of value two of its defining triangular numerator together cost at most ten. Apply middle-nine to the levels zero, one, two, in lifted dimension at most four.

Sites can be generated as four nonnegative integers of sum three. An outer edge sets two coordinates to zero, and an inner line sets one coordinate to zero and a second one to one. In each case order by one of the two remaining coordinates.

Fix one facet of population at most twenty, if there is one. The exterior is a translate of $2\Delta_3$, carrying at least 27. Enumerate the four ordered vertex counts in $0,\ldots,4$, and independently choose the six edge midpoint counts in that range subject to the corresponding three-position tests. The exterior counts at masses $27,\ldots,32$ respectively are
$$
13050,\quad4632,\quad1282,\quad242,\quad24,\quad1,
$$
with none higher. Each line of the original tetrahedron crossing between the chosen facet and its exterior has exactly one site on the chosen facet. For each of the ten facet positions, keep the counts in $0,\ldots,4$ passing these crossing lines. The centroid is unrestricted at this step. Reject an empty list or a sum of all ten maxima and exterior mass less than 47. This leaves
$$
5948,\quad1368,\quad247,\quad25,\quad3,\quad0.
$$
Loop over the ten lists in site order, stopping when the facet exceeds twenty, the upper bound for total mass falls below 47, or a completed line fails. This leaves **207720** tables. The inner-line middle-nine tests leave **517**. No symmetry reduction is used. The following properties can be checked on those 517 tables.

* Total mass is 47 and the chosen facet has mass 19 or 20.
* Each other facet carries at least 21. Each of the three edges going out from the chosen facet carries at least seven.
* At least two edges of the chosen facet carry at least five.

### Gluing the local tetrahedron

An edge of mass at least five spans its projected line and has height rank two on its projected relations. Thus the three rational facets in the preceding case have one common rational frame for the remaining heights. On each facet the height vectors are affine in the projection modulo rational values. They agree on each entire common edge, so their predictions agree even at a missing vertex. Interpolate the four predictions and subtract a lift of the resulting affine function. The heights are now rational on the three facets.

The remaining facet has at least 19 labels. Its lifted dimension is four by the three-dimensional cap nine. It has at least one additional rational row over its projected plane by terminality. Evaluate its height covector on relations of an edge of mass at least five. The rank-two observation makes the covector rational. The affine correction is rational on two edges of the facet that have at least five labels. Their sites span its plane, so it is rational throughout. This supplies an extra global rational reading, impossible.

If all four facets have mass at least 21, at most one edge has mass at most four. Indeed two opposite such edges together with the two intermediate parallel planes would cost at most $4+4+18+18=44$. Take the coordinate to be the sum of the two numerators for one edge. At each intermediate value the six positions are covered by two lines. For two adjacent edges of mass at most four, their common facet costs at most $4+4+9+4=21$ by counting all three edges and the center. Equality requires no vertex population because of double counting. The third edge then costs at most eight, a contradiction. Thus all rational facets share the same frame and their predictions agree on all but at most one common edge. At each vertex its three incident facets are still connected by these agreements. Interpolation of the four predictions again contradicts the full rational rank. This proves the local claim. $\square$

## Model 12. A tetrahedron of heights two, three and six

The model has integer coordinates $x,y,z\ge0$ with $x+2y+3z\le6$. Use the following rows of site indices, each row listed in order of increasing $x$.

| $z$ | $y$ | Sites |
|---:|---:|---|
| 0 | 0 | 0,7,12,16,19,21,22 |
| 0 | 1 | 3,9,14,18,20 |
| 0 | 2 | 5,11,15 |
| 0 | 3 | 6 |
| 1 | 0 | 1,8,13,17 |
| 1 | 1 | 4,10 |
| 2 | 0 | 2 |

Write $D$ for the ground facet $z=0$, $E$ for $y=0$, and $F,G$ for $x=0$ and $x+2y+3z=6$ respectively. All lattice points are on these facets. Denote the ground populations in order of $y$ by $A,T,U,V$ and the line at $z=1,y=0$ by $H$.

By the [cover of model 12](spatial.md#coordinates-and-covers),
$$
N\le Y+X+27,\qquad X\le\lfloor(N-1)/4\rfloor,\qquad Y\le\lfloor(N-1)/2\rfloor,\qquad N\le105.
$$
We will exclude the entire case
$$
n_2=n_4=n_{10}=9.
$$
In particular this excludes $N\ge102$. Indeed checking the four integers $102,\ldots,105$ leaves $(N,X,Y)=(102,25,50),(103,25,51),(105,26,52)$, each requiring equality in the cover.

The middle-nine tests on $(2,4,5)$ and $(2,10,15)$ give $n_5,n_{15}\le1$. In particular
$$
\begin{aligned}
|D|&=N-|H|-27\ge N-X-27\ge46,\\
A&\le Y-|H|-9\le 2Y-N+18\le17,\qquad U\le11,\\
T+U+V&=N-|E|-18\ge31,\qquad T\ge11 .
\end{aligned}
$$
Also $A\ge N-2X-47\ge2$ and $U+V\ge31-X>0$. Hence $E$ is **rational** by the strengthened line test on $H$, whose size is at least $N-Y-27\ge22$. The ground sites span a plane, and the lifted rank of $D$ is five since $T\ge11$ on a line implies height rank three on its projected relations.

### The two smaller facets

In $F$ the only integral mean needing a new mixed-site test beyond $D,E$ is site 4. Indeed the other sites lie on $y=0$, on $z=0$ or are the vertex 6. Take the union of all positive supports for this mean. A representation positive throughout the union follows by averaging, and the center gives a signed representation. If no other site occurs, its nine labels can be placed independently. Otherwise the entire apex site 2 is included, since any representation beyond site 4 needs labels at both $z=0$ and $z=2$. The same selection applies in $G$ at site 10. We refer to the selected supports as the two side supports.

Each side support is terminal. In fact, the apex has full height rank and the support gains at least one rational row beyond the base by activity. If it gained just one, the center range argument would give at most eight center labels.

### A nonterminal ground facet

Suppose $D$ is nonterminal. Its full rational rank is then two or three. At $y=1$ its rational projection has a hollow section on the labels of that row. Indeed they span the full inverse image of the line in the projection by the height rank noted above, and there are sites on both sides. Thus $T\le18$ by the specified-projection bound in affine dimension four. Consequently $V\ge31-18-11=2$. The affine form $y$ is integral on the normalized ground lattice.

We show that $D$ has a nonconstant binary rational row. In rank two the [planar classification](triangle.md#algebraic-formulation) gives either a doubled triangle or two parallel lines. A doubled triangle would have all six sites occupied since $|D|\ge46$. This is impossible since every integral affine reading then has even width and $y$ has width three.

In rank three suppose no such binary row exists. The full rational projection is hollow and has two further heights. Each projected point costs four, each line nine and each plane $X$. A projection into a doubled triangle costs at most 44 for $X\le25$ by the [second doubled triangle proof](triangle3.md#a-second-doubled-triangle-costs-at-most-44), which uses only these caps, the full rank three and middle-nine. For $X=26$ we have $|D|\ge52$. In a projection into a doubled triangle, each of the six sites costs nine and each side costs $X$. A midpoint of mass nine makes that side cost at most 19 by the middle-nine test in lifted dimension at most four. But each side would need at least $52-27=25$ labels. Hence all three midpoints have mass at most eight, giving a total of at most 51, impossible.

In the bounded three-dimensional models use the [line and singleton covers](tetrahedron.md#bounded-models). Models 4 and 11 cost at most $X+20$ by their thirteen coplanar sites and five others. In model 10 the ground, doubled triangle at height one and apex cost $X+18+4$. In model 12 the ground and exterior cost $X+9+3\cdot4$. Since $|D|-X\ge N-2X-27\ge22$, only models 8 and 10 remain, with equality in model 10.

### Finite check of the two local projections

Write $p$ for the sites of the local model, in the same arrays as before. The original $x,y$ are integral affine functions of $p$. Integrality holds on the entire model lattice because the local lattice is generated by the occupied columns. Use $b(S)$ given by the minimum of $4|S|$ and $9+b(S\setminus L)$ over lines $L$ containing at least three sites of $S$.

1. Write $y=n\cdot p-d$. The row $y=1$ has at least eleven labels, so has three noncollinear projected sites. Take every nonzero cross product of differences in a triple of model sites and divide by the gcd of its entries. Use both signs and the first three positive integer multiples, since some occupied site has $y=3$ and some has $y=0$. For every distinct $d=n\cdot p$ form sets $S_i$ at values $d+i$, $i=0,\ldots,3$. Require $b(\bigcup_i S_i)\ge46$ and
   $$
   \sum_{i=0}^3\min(b(S_i),c_i)\ge46,\qquad (c_0,c_1,c_2,c_3)=(17,18,11,9).
   $$
2. Choose a site of $S_3$ and a noncollinear triple in $S_1$. Prescribe $x=0$ at the first and any ordered triple of values in $\{0,1,2,3,4\}$, not all equal, on the other three. The four points determine $x$ uniquely, and we keep only integral coefficients. Discard duplicate pairs of affine functions. Remove positions outside $0\le x\le6-2y$ from each $S_i$, giving $R_i$. Group $R_i$ into fibers $R_{ij}$ by $x=j$ and put
   $$
   k_i=\min\left(c_i,b(R_i),\sum_j\min(b(R_{ij}),h_{ij})\right).
   $$
   Here $h_{ij}=9$ except $h_{20}=h_{22}=1$ by the two middle-nine tests. Require
   $$
   b\left(\bigcup_i R_i\right)\ge46,\qquad \sum_i k_i\ge46,\qquad k_1+k_2+k_3\ge31.
   $$
3. Count each distinct pair of functions once. The following are the counts by $(k_0,k_1,k_2,k_3)$.

| Local model | Bounds | Count |
|---|---|---:|
| 8 | $(9,18,10,9)$ | 24 |
| 8 | $(13,17,10,8)$ | 24 |
| 8 | $(12,17,9,9)$ | 48 |
| 8 | $(17,18,9,4)$ | 24 |
| 10 | $(17,18,9,4)$ | 18 |
| 10 | $(12,17,9,9)$ | 18 |
| 10 | $(12,18,10,9)$ | 12 |
| 10 | $(16,18,9,9)$ | 12 |
| 10 | $(17,17,10,4)$ | 12 |
| 10 | $(17,17,9,8)$ | 6 |
| 10 | $(17,17,10,8)$ | 6 |

If $X\ge25$, we have $|D|\ge49$. This is impossible in model 8 by the table and in model 10 by $|D|\le X+22$ and $|D|\ge N-X-27$. Thus $X\le24$ in the last check.

Enumerate a population from zero through four at every retained model site, with the following upper bounds on sums.

* Use $k_i$ on $R_i$, $h_{ij}$ on each fiber, nine on every line of the local model and 24 on every plane. Use 24 also on the inverse image of each line of the original ground projection. In local model 10 use eighteen on the layer of local height one.
* Apply middle-nine on parallel lines. For each local line containing at least three sites, let $v$ be a direction and $r$ a point on it. Group all other sites by the value of $v\times(p-r)$. If the line has mass nine, for each nonzero value and its negative the two group masses together are at most ten. The three lines are coplanar and equally spaced, so the lifted dimension is at most four, as required.

Require total at least 46 and mass at least 31 off $R_0$. The result is **zero tables in both models**. To reproduce efficiently, use permutations of the four tetrahedral numerators in model 8 and of the three coordinates $(p_1,p_2,4-p_1-p_2-2p_3)$ in model 10, where $p_3$ denotes height. Also allow reflection $x\mapsto6-2y-x$. This leaves five and twelve orbits respectively. At each recursive population assignment stop if an upper bound fails or if assigned mass plus a cover of the unassigned positions costs less than 46. A cover can be computed recursively by choosing one remaining position and minimizing over bounds covering it, adding the cover cost on the remaining positions outside that bound. These instructions use finite integer comparisons only.

### Completing the case of three nines

Thus a nonterminal $D$ has a nonconstant binary rational row. Its layers each have at least $N-2X-27\ge22$ labels and lifted affine dimension at most four. Each is rational. If the binary row is already a projected row, the two layers alone suffice on $D$. Otherwise its height coefficient spans the coefficient line of $D$, and we select this line to retain the binary test.

There are now at most three proper coefficient spaces, one for the ground and one for each side support. The rational facet $E$ and the rational layers need no additional marks. By the [three-subspace fact](four.md#step-1-separate-the-target-into-summands) a single basis makes all three rational. Specialization therefore excludes every comparison by the selected terminal sets and the binary layers, a contradiction. This proves $N\le101$ in model 12 and shows that the remaining cases must have $25\le n_2+n_4+n_{10}\le26$. $\square$

### The remaining ground facets

Set $d_i=9-n_i$ for $i=2,4,10$ and $d=d_2+d_4+d_{10}$. We now have $1\le d\le2$. The earlier count gives
$$
|D|\ge N-X-27+d\ge47,\qquad |D|-X\ge22+d,\qquad
|H|\ge N-Y-27+d\ge22+d .
$$
Thus $H$ is rational. When $A>0$, $E$ is rational by the strengthened line test. When $A=0$, comparisons on $E$ are confined to $H$ or to the apex, since the occupied $z$ levels there are one and two.

The ground has lifted dimension five since its size exceeds $X$. If nonterminal, the [local bound](#a-local-bound-in-affine-dimension-five) forces a nonconstant binary rational reading. Its two layers are rational since each has mass at least $22+d$. Consequently the required ground spaces are either all full, or there is one proper coefficient space $C_D$, a plane in the terminal case or a line in the binary case. In the binary case, if the reading is already projected, we need no proper space. Here a proper space is called a *mark*. A required full coefficient space is always rational. Even when there is no mark we select the indicated rational sets to retain their comparisons. If $C_D$ is a line, every site on $D$ carries at most eight labels by the two layers.

The geometry in $F$ is particularly simple. At $z=1$ the section from the other positions is the convex hull of the point of ordinate zero if site 1 occurs and the midpoints between site 2 and any occupied ground sites $0,3,5,6$. Taking representations of ordinate one shows that the mixed support is of one of two kinds.

* The line $(2,4,5)$, using all its labels.
* The whole occupied facet, with site 6 present and at least one of $0,1,3$ present.

If no such representation exists, its center can be handled independently. Reflection $x\mapsto6-x-2y-3z$ gives the same description for $G$, exchanging $4,10$ and the pairs $(0,22),(1,17),(3,20),(5,15)$.

### The endpoint sets on a nonterminal side

If both side supports are terminal or absent, specialization uses at most three marks, just as above. When $A=0$ select $H$ and cover the apex by a side support, or independently if neither is present. Suppose henceforth that the side of site 4 is nonterminal, after reflection if necessary.

As before the side has height rank three on projected relations, and one additional rational row $s$ up to the base. Use the integer normalization on base relations and subtract the value of one center label. All signed readings over site 4 form $\mathbb Z$. The center has at least seven labels, so its range is positive and integral. The argument of the [cube section](#a-nonterminal-face) puts the whole interval of readings of representations of this site at $[0,1]$ after translation, with both ends occupied by center labels. In particular $n_4\le8$. Write $f$ for the primary coefficient line giving $s$. It is rational in the apex frame by evaluation on differences at site 2.

For $t=0,1$, take the union $J_t$ of positive supports at the center with reading $t$. The union has a representation using all these labels and a signed representation by a center label. It includes at least three center labels, since each level at that site holds at most four. On $J_t$ the reading $s$ is affine in the base. Indeed a positive representation on the entire set can be perturbed in either direction along any affine relation among those labels in the base. A change in $s$ in either direction would contradict the endpoint condition. Thus $C_{J_t}$ contains $f$. By activity $J_t$ is terminal since only two further rows are available. Its mark, if proper, is a plane through $f$.

Select the side and those two terminal sets. Every comparison over site 4 must use an endpoint because the signed value of $s$ is integral. Exactly the same rule applies to a nonterminal side at site 10, with primary line $g$. We use the following observation repeatedly.

> One nonterminal side alone can be normalized together with any **one** further mark. With two distinct endpoint planes their intersection is already the primary line. Otherwise there are at most three subspaces to normalize.

Thus if the side at site 10 is absent or rational, or if it is terminal and we have no ground mark, we are done. For the apex when $A=0$, a present rational or terminal side covers it. If the side at 10 is absent then $n_{15}=0$, and the bound $n_5\le2$ established next gives $|D|\le X+11+9$ when $A=0$, impossible.

### Two counts for the common edge

For the nonterminal side at 4,
$$
n_2+n_4+n_5\le18 \quad\text{if } n_5>0.
$$
For a line support this is the rank-four terminal threshold. In the whole facet the line $(2,4,5)$ is straddled because at least one of $0,1,3$ and also 6 occur. Apply the line test. In particular $n_5\le d_2+d_4\le2$. On the other side, if nonterminal then $n_{15}\le d_2+d_{10}$ by the same argument. If it has a proper terminal plane then $n_2+n_{10}+n_{15}\le20$ when $n_{15}>0$ by the rationality threshold. Also $n_{15}\le1+d_2$ whenever $n_{10}=9$ by middle-nine.

In the cases still at issue this gives the following upper bounds. The middle column uses $n_{11}\le9$ and the last uses $n_{11}\le8$ in the presence of a ground line mark.

| $(d_2,d_4,d_{10})$ | $U$ | $U$ with ground line |
|---|---:|---:|
| $(0,1,0)$ | 11 | 10 |
| $(1,1,0)$ | 13 | 12 |
| $(0,2,0)$ | 12 | 11 |
| $(0,1,1)$ | 13 | 12 |
| $(0,1,1)$ and both nonterminal | 11 | 10 |

Since $|D|-X\ge22+d>U+9$, this also gives $A>0$. In particular $E$ is rational. Use a single height frame in which all heights on $E$ are rational after an affine correction in the base. This is possible by its rationality and the full apex site.

If there is a ground mark then $T\le20$ by the strengthened line test. For a ground line $T\le18$. Indeed the ground has positions beyond $y=1$ because $|D|\ge47$, $A\le17$ and $T\le X\le25$. Thus $A\ge10$ in the ground line case by $A=|D|-T-U-V$, using $V\le8$ and the table. With a ground plane and $A\le9$, the same bounds give $V\ge7,6,7,6,8$ respectively in the five rows of the table.

### Postponing a terminal endpoint

Suppose $A\ge10$ and there is a ground mark. The common edge of $D,E$ spans a line and has height rank three on its projected relations. It follows that $G_D$ consists of rational covectors in the chosen frame. Moreover each of them gives a single rational reading on $D\cup E$ after an affine correction. Indeed the correction on $D$ is rational on the common line since the heights there are rational. Extend the correction to the whole projection with rational restriction to $E$, using that line of agreement.

For an endpoint $J=J_t$, let $R$ be the labels there outside the center. These belong to $D\cup E$. If $C_D$ is not contained in $C_J$, the restriction to $R$ is rational. Indeed its own coefficient space contains both $C_D$ and $C_J$, which together span the dual. This allows us to omit the mark of $J$ from the simultaneous normalization.

Here are the details. When $R$ is nonempty, require the rational dependencies on $R$ of the full lifted columns to be preserved and the rank to remain the same. These are rational linear equations and a nonzero minor, witnessed in every height frame by the original array. Separately specialize $J$ as a terminal set, also retaining this rational restriction and rank on $R$. In the separate specialization choose a basis making the nested pair $f\subset C_J$ rational and require a rational generator of the primary line evaluated on the heights to be affine in the projection on $J$, a rational linear constraint. In the simultaneous specialization impose this affine constraint only on $R$ while retaining the primary reading of the entire side.

Use two complementary height coordinates in each realization, since on $J$ the primary row adds nothing to the projection. The two rational configurations of $R$ have the same affine dependencies over the projection. Hence an invertible rational linear transformation in the two complementary heights, followed by adding affine functions of the projection, matches them exactly. To see this, first identify the two image spaces of the heights on projected relations of $R$ by their equal kernels, extend the identification to the entire height plane, then absorb the difference by the projected rows. Copy the transformed private center labels from the separate specialization in these two coordinates, keeping their primary values from the simultaneous specialization. The prescribed reading $s$ remains affine on $J$ and every other test is unchanged. If $R$ is empty one just uses a rational hollow set of at most four points at the fixed primary value. The two endpoints have disjoint private labels, so these choices are independent.

Only planes $C_J$ containing $C_D$ remain. For a ground plane they must equal that plane. For a ground line $b$ distinct from the primary line $f$, they must be $b+f$. These are rational in the chosen frame, as are all primary lines and any terminal side plane by the common apex.

The sole exception is when the ground line $b$ equals a primary, say $f$. If the other side is terminal, use the two possible planes through $f$ and its one further plane. If the other side is nonterminal with $g\ne f$, the additional endpoint plane on it is at most $f+g$. Normalize this plane and at most two others through $f$ by the three-line normalization in the quotient by $f$. Choose $g$ itself as the lift of its quotient direction. This makes the entire list rational.

If $b=f=g$, the same nonzero rational covector in the apex frame belongs to the rational spaces of both sides and the ground. This follows from the rational bases of these spaces in that frame. The resulting global contradiction is detailed below.

### The ground plane with a short common edge

Suppose $A\le9$ and a ground mark is needed. By the table the mark is a plane and $V\ge6$.

First, both sides cannot be nonterminal. In that case $d_4=d_{10}=1$, $n_2=9$, $V\ge8$ and $|H|\ge24$. If a side is a line, for example $(2,4,5)$, then $n_1=0$ since site 6 is occupied. Consequently $n_{17}\ge6$. On the other side site 10 is the centroid of $2,17,6$. A primary reading there has range at least two on the nine-label apex, at least one at 17 and at least one at 6. The mean interval therefore has length at least $4/3$, impossible.

If both sides are whole facets, any occurrence of site 0 or 3 would express site 4 as the midpoint of the apex and a convex combination of ground sites of mean ordinate two involving site 6. Again the mean interval would have length greater than one, since the apex range is at least two and the range at 6 is positive. Thus site 1 must occur. By reflection site 17 occurs too. The centroid comparison at each side forces the apex range to be exactly two, the range at site 6 one and the range at site 1 or 17 zero. Therefore $n_1,n_{17}\le4$. Since $|H|\ge24$, sites 8 and 13 must both have at most eight. Indeed, with nine at 8, middle-nine gives $n_1+n_{13}\le10$ and hence $|H|\le23$, and the other case is symmetric. This forces $n_1=n_{17}=4$.

At each attained end of the centroid comparison, all four labels at site 1 and four at site 6 occur, since $V\ge8$ and its range is one. At one end the apex contributes at least three labels, because at most four of its nine are at the intermediate value. There are four center labels at each end. This contradicts the [full-center deficit](global.md#a-full-site-as-a-prescribed-mean) applied with two free heights to that end, whose three corners together cost at most nine.

Now only the side at 4 is nonterminal. Its two endpoint planes, the plane from the other side and the ground plane give at most four planes. If the two endpoint planes are not distinct proper planes, the primary line and the remaining at most three planes require a small check. With one endpoint plane $P$ through $f$, the list consists of $f\subset P$ and two more planes. Three planes always admit simultaneous rational coordinates. If their normals are independent, choose coordinate planes and rescale the axes of $P$ to make $f$ rational. If the planes are distinct through a line, normalize them in the quotient by that line, then choose a lift in $P$ making $f$ rational. Fewer restrictions only simplify the choice. With two distinct proper endpoint planes their intersection is $f$, so by the [four-plane normalization](tetrahedron.md#why-the-terminal-restrictions-fit-together) the only case left has four distinct planes through $f$.

Here the side at 10 must be the whole facet $G$. If it were a line, $n_{17}=0$ since site 6 occurs, and hence $n_1\ge5$. When $n_2=9$ the centroid comparison at 4 from sites $2,1,6$ is impossible by the interval length. When $n_2=8$ we have $n_4=8$, $|H|\ge24$, $n_1\ge6$ and $V\ge6$. The same centroid comparison forces all three corner ranges to be one. Its two endpoints each contain four center labels. The full-center deficit gives at most nine corner labels at each endpoint, contradicting the combined corner count at least $8+6+6=20$.

A rational generator of $f$ in the apex frame belongs also to $G_G$ by evaluation at the apex. It belongs to $G_D$ as well. Indeed $G_G$ and $G_D$ give distinct planes through $f$, both rational in the frame of three independent differences at site 6. Their intersection has a generator in both rational spaces. The part of $f$ in $G_G$ has rational dimension one, so our original generator works.

### Gluing a common primary

In the two outstanding cases a nonzero covector gives rational readings after separate affine corrections on $D,E$ and on both side supports. It is rational in the apex frame. Modulo $\mathbb Q$ its height evaluations agree with an affine function on each of these sets.

If $A\ge10$, the functions on $D$ and $E$ agree along their entire common edge. They therefore extend to one affine function on the three-dimensional base. The other two functions agree with this extension as well. For a line support the two endpoints already lie on $D$ and $E$. For a whole side facet, say $F$, site 2, site 6 and a site among $0,1,3$ are present and span the facet. Each is on $D$ or $E$.

For $A\le9$, $G$ is a whole facet and $V\ge6$. If $A$ occupies two or more positions the same argument works. Otherwise $A$ consists of one occupied position since $A>0$. The common affine predictions of $D,E$ there need a second position to identify them on the edge. We detail this case separately below.

In this singleton case the table gives $A\ge |D|-20-U-9\ge6$. Therefore $C_D$ is rational in the apex frame, by evaluation at this single large site of $E$. Consider the noncenter positions of the side support at 4. They lie on two lines, in $E$ and $D$ respectively, meeting at position 0. If both lines have at least two distinct occupied positions on this support and site 0 is absent, the common primary gives agreement of the $E,D$ predictions at the missing vertex 0 by way of $F$. Together with their agreement at the singleton position this gives agreement along the common edge, as required.

In every other case each ground gain induces a rational reading on the noncenter labels of this side after a single affine correction on $F$. Indeed on $D$ its values are affine modulo rational values, and on $E$ the covector is rational in the chosen frame. These affine prescriptions on the two lines agree at site 0 if it is occupied. If one line supplies at most one position, the prescriptions still extend since the extra point is either already the intersection or is independent of the other line. Thus the endpoint postponement argument applies on $F$. Both endpoint planes differ from the ground plane, so neither is needed. The remaining marks are rational in the apex frame.

Whenever the affine functions do extend to the whole base, subtracting a lift from $K/\mathbb Q$ gives an extra global rational row. This is impossible in full rational projection dimension three.

### No ground mark and two nonterminal sides

The one case still to treat is when both sides are nonterminal and no ground mark is needed. Here $d_4=d_{10}=1$ and the bounds on $N,X,Y$ force $N=97$, $X=24$, $Y=48$, $|H|=24$ and $|D|=48$. In particular $A\le15$, $U\le11$ and $E$ is rational.

For $f\ne g$ there is no obstruction. Each primary line has at most two planes through it to normalize. In a basis $e_1,e_2,e_3$ with $e_1,e_2$ generating $f,g$, the planes through $f$ other than $f+g$ are spanned by $e_1,e_3+a e_2$, and similarly for $g$ with parameters $b$ on $e_1$. Independent rescaling of $e_1,e_2$ and adding a combination of them to $e_3$ permit independent affine changes of $a$ and $b$. Each list of at most two values can be made rational.

Take $f=g$. If $V\le2$, then $A\ge48-24-11-2=11$. Also $U+V>0$ and $T\ge48-15-11-2=20$. Thus the ground is terminal by the line test, hence rational since there is no mark. Its full space of height covectors is rational in the apex frame on $D\cup E$ by the argument for $A\ge10$. All proper endpoint planes can therefore be postponed.

Finally let $V\ge3$. Any endpoint set that does not use site 6 has, outside its own center, only labels at the apex and possibly the singleton 5 or 15. This follows from the ordinate-one section description. The apex is rational in the chosen frame, and adding one label at a different projected position preserves rationality. Such endpoint sets can all be postponed. If one side is a line this already leaves only one pencil of at most two planes through the common primary.

Suppose both sides are whole facets. If the common primary is constant at site 6, each remaining endpoint using that site includes all its labels by redistribution. Two independent differences there span the kernel of the primary covector. In a basis making these differences rational, the common primary and all remaining endpoint planes are rational by the [two-difference argument](#comparing-the-coefficient-spaces).

Otherwise the reading has positive range at 6 on both sides. The midpoint test as above excludes sites $0,3,20,22$. Thus $1,17$ occur. The centroid comparisons with apex range at least two and positive range at 6 again force the ranges at $1,17$ to be zero, the apex range two and the range at 6 one. As above $|H|=24$ implies $n_1=n_{17}=4$. Both endpoint sets on each side include this entire four-label site since the centroid interval has length one. The two-difference argument now works in the apex frame, where $E$ is rational.

In all cases the retained spaces admit a common rational basis. The simultaneous specialization and the independent endpoint completions therefore give a rational admissible array of size $N>L(6)$. This excludes model 12. $\square$
