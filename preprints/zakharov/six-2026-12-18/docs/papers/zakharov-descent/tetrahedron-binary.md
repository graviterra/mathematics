# Four binary readings on the tetrahedron

[Spatial setting](spatial.md#setting-and-inputs) · [Layer bound](tetrahedron3.md#a-layer-on-the-triangular-grid-costs-at-most-24) · [Changing heights](perturbation.md)

**Verification.** [Lean](../../../TetraStereo/Combinatorics/ZakharovSixBinaryFaces.lean) proves the exchange from eight rational levels, the score identity on the labels, the matching contradiction from edge bounds and the affine cube obstruction. The [finite check](../../../validation/check_zakharov_binary_faces.py) enumerates the ordered tables and matches the edges. It is separate from the Lean proof. The derivation of the local tests, the geometric classification at twenty and the rationality theorem above twenty remain external inputs. We use the earlier written inputs on [middle-nine](tetrahedron.md#two-tests-on-lines), [deficits](README.md#three-of-the-four-population-patterns-are-impossible) and [twenty labels](section19.md#twenty-labels).

Consider an admissible algebraic array over $K=\overline{\mathbb Q}$ with three rational coordinates $p$ taking values among the twenty sites of $3\Delta_3$, three height rows $Y$, and $N\ge97$ labels. Use four nonnegative integral coordinates $p_i$ of sum three, so their span includes the constants. Let $F_i$ be the labels where $p_i=0$.

**Theorem.** Suppose that on each face there is a reading
$$
                  s_i=f_iY+\phi_i(p)\in\{0,1\},
                  \qquad f_i\ne0
$$
with $f_i$ a height covector and $\phi_i$ affine over $K$. Then every one of the eight levels has at least twenty labels and is rational, meaning its rational evaluation rows span its entire evaluation space over $K$. There is an admissible realization with four rational coordinates and two further heights. If the four covectors span the dual of the height space, or determine at most three distinct directions, there is a fully rational realization.

Thus this case is impossible at maximal rational projection rank three, the condition called **higher** in [Peak](../../../TetraStereo/Combinatorics/ZakharovSixCritical.lean#L49-L55) with indices $h=3,k=2$ there. The theorem makes no assumption on corner masses or on how the two readings on a shared edge are related. A binary reading entirely in the projected coordinates does not meet the hypothesis.

## The count on eight levels

Each level has two free heights over a triangle of ten sites. Indeed one can eliminate a height using $f_i\ne0$. This keeps the evaluation row space on every subset, so the level is admissible. For each level put
$$
 n=\text{its mass},\qquad c=\text{its centroid mass},\qquad
 A=\text{the sum of its three corner masses},\qquad
 e=3n+3c-A-72 .
$$
The choice of $e$ gives the exact identity
$$
                    \sum_{\text{eight levels}} e=6N-576\ge6.
$$
Indeed a tetrahedral corner is counted on three faces with coefficient two, a noncorner edge position on two faces with coefficient three, and a face centroid on one face with coefficient six.

We give the finite check in detail. Use ordered tables
$$
 T=(i,j,k,a,b,d,e_0,f,g,c)
$$
whose cyclic boundary runs $i,a,b,j,d,e_0,k,f,g$, with corners $i,j,k$. Here $e_0$ denotes a population. Each entry is between zero and four. The [triangular grid bound](tetrahedron3.md#a-layer-on-the-triangular-grid-costs-at-most-24) gives $n\le24$. The following tests are necessary.

1. The lines $(i,a,b,j),(j,d,e_0,k),(k,f,g,i)$ and $(a,c,e_0),(b,c,f),(d,c,g)$ have mass at most nine. At nine use the [exact line lists](tetrahedron.md#model-8-within-a-facet). For three sites these are $144,333,441$. For four they are $0144,0333,0441,1224,1332,1413,2142,2223,3033$ and their reversals.
2. If $(b,c,f)$ has nine, require $n-i\le19$, and likewise $n-j\le19$ at nine on $(a,c,e_0)$ and $n-k\le19$ at nine on $(d,c,g)$. Removing that corner leaves three equally spaced levels with nine in the middle. If they cost at least twenty together, they are terminal by the [dimension-four bound](triangle.md#algebraic-formulation) and have a rational realization preserving the levels. Both extremes must occur by the line cap. This contradicts middle-nine.
3. Use the [deficit theorem with equality cases](README.md#three-of-the-four-population-patterns-are-impossible). Write $D(m\mid x_1,\ldots,x_b)$ for its test when the site of load $m$ is the average of the indicated other sites, with repetitions. Skip the test if any entry is zero. Otherwise require
   $$
      \sum_{\nu=1}^b (4-x_\nu)\ge \min(m,2)+\mathbf1_{m=4}.
   $$
   At equality for $m=3$ require two triples, with all other entries full. At equality for $m=4$ require a singleton or three triples, with all other entries full. Apply the four tests
   $$
       D(a\mid i,b),\quad D(b\mid a,j),\quad
       D(a\mid i,i,j),\quad D(b\mid i,j,j)
   $$
   on the first outer edge and cyclically on the other two. Apply $D$ at $c$ with each of the following lists.
   $$
   (a,e_0),\ (b,f),\ (d,g),\ (a,d,f),\ (b,e_0,g),\
   (i,j,k),\ (i,d,e_0),\ (j,f,g),\ (k,a,b).
   $$

Loop over the seven entries $c,a,b,d,e_0,f,g$ from zero to four. Test the inner lines and the first five lists at $c$ before looping over $i,j,k$ from zero to four and applying the remaining tests. It suffices to take $18\le n\le24$, since $n\le17$ gives $e\le-9$. Count all ordered tables, retaining those with $e\ge-8$. The counts are

| $e$ | $18\le n\le19$ | $20\le n\le24$ |
|---:|---:|---:|
| $-8$ | 7413 | 7083 |
| $-7$ | 3936 | 7092 |
| $-6$ | 1248 | 6506 |
| $-5$ | 420 | 4398 |
| $-4$ | 126 | 2877 |
| $-3$ | 6 | 1870 |
| $-2$ | 0 | 834 |
| $-1$ | 0 | 360 |
| 0 | 0 | 221 |
| 1 | 0 | 42 |
| 2 | 0 | 6 |
| $\ge3$ | 0 | 0 |

In particular every level has $e\le2$. The identity on eight levels now requires each $e\ge-8$, so all levels are included.

## Matching the edges

Suppose one distinguished level has at most nineteen labels. Its score $e$ is at most $-3$. The face containing it therefore has total score at most $-1$. The other three faces have score at most four each, so each has score at least $6-(-1)-2\cdot4=-1$. The distinguished face itself must score at least $6-3\cdot4=-6$.

For tables $T,U$ add their ten entries component by component. Let $E(T,U)$ be the ordered triple of outer edges of the sum in the cyclic order used above. Each edge is its ordered list of four loads. Construct a table $M(x)$ of maximum face scores for a specified first edge $x$.

* Write $\mathcal T_a$ for all level tables with score $a$ in both columns above. For $-3\le a\le2$ and $\max(a,-1-a)\le b\le2$ loop over $\mathcal T_a\times\mathcal T_b$. Keep both orders when $a=b$, including repeated tables. For $E(T,U)=(x,y,z)$ record $(a+b,y,z)$ under $x$. Take $M(x)$ to be the largest recorded score, leaving it undefined at unrecorded edges. There are 1584 first edges. The numbers of pairs at scores $-1,0,1,2,3,4$ are respectively $125844,68965,11442,3090,252,36$. The names and orientation of the vertices can be chosen freely because all ordered level tables were retained.
* For $-8\le a\le-3$ take the first column alone for the distinguished level $T$ of score $a$. For $-6-a\le b\le2$ pair it with every $U\in\mathcal T_b$. If $E(T,U)=(x,y,z)$ require all three values of $M$ to be defined and test
  $$
                   a+b+M(x)+M(y)+M(z)\ge6 .
  $$
  Exactly six ordered pairs survive. They all have $(a,b)=(-6,2)$ and the displayed sum equals six. Their three distinct triples of edges are the cyclic rotations of
  $$
            ((2,4,4,4),(4,4,4,4),(4,4,4,2)).
  $$

Every neighboring face must attain its maximum. The entries under these three edges at maximum are as follows, suppressing repetitions.

| First edge | Maximum | Second edge | Third edge |
|---|---:|---|---|
| $(2,4,4,4)$ | 3 | $(4,4,7,3)$ | $(3,6,6,2)$ |
| $(4,4,4,4)$ | 4 | $(4,4,4,6)$ | $(6,4,4,4)$ |
| $(4,4,4,2)$ | 3 | $(2,6,6,3)$ | $(3,7,4,4)$ |

The third vertex of each of these neighboring faces is the same corner opposite the distinguished face. Its loads would have to be $3,6,3$ simultaneously. This proves that all eight levels have at least twenty labels.

## The equality case at twenty

The [dimension-four bound](triangle.md#algebraic-formulation) gives rationality at twenty-one or more. At twenty the level has affine dimension four since dimension three costs at most nine. If it is nonrational, its full rational projection has dimension three and is hollow in its generated lattice. The [twenty-label model argument](section19.md#twenty-labels) forces the cube with occupied vertices and all six face centers. This part of that argument uses no prescribed ternary reading. Models 8 and 10 there are removed by their own middle-nine readings.

On the abstract unit cube the three surviving coordinates of $p$ are nonnegative integral affine readings adding to three. Each is nonconstant since the projected triangle spans a plane by the line cap nine. In each reading the three slopes are integers by evaluation on vertices and all have the same parity by evaluation at each face center. Hence its width, the sum of the absolute slopes, is at least two. Its average on vertices is its minimum plus half its width, so is at least one. The three averages sum to three. Thus each width is exactly two and each slope vector has a single nonzero entry $\pm2$. Three such vectors cannot sum to zero, as is seen by dividing by two and summing all entries modulo two. This proves rationality at twenty.

## Preserving the eight levels

On each level $J$ impose that the changed heights kill the entire rational kernel of $(p,Y)|_J$ and preserve a nonzero minor of the original rank. The kernel here consists of rational column relations. Rationality of $J$ makes these conditions sufficient to keep its entire row space over $K$ and hence every restricted evaluation space on its subsets.

If the covectors span three dimensions, choose three of their directions as coordinate axes and rescale independently so the remaining covector has direction given by a vector of zeros and ones. For at most three distinct directions of rank two, choose two axes and normalize the possible third to their sum. Rank one needs just a single axis. In these cases use rational representatives $g_i$ of the resulting directions and impose on each face
$$
                   g_iY'=\lambda_i s_i+\psi_i(p),\qquad
                   \lambda_i\ne0 .
$$
The equations in the heights, scales and affine corrections are linear over the rationals. The original solution in the chosen frame satisfies them and all the rank tests. Parametrize their solution space over $\mathbb Q$ and avoid the finitely many nonzero polynomial zeros. This gives a rational solution.

If the covectors have rank at most two, one may instead take a nonzero height vector $z$ killed by all four and a covector $u$ with $uz=1$. Put
$$
                       Y'=Y+z(r-uY).
$$
Require $r$ to kill all the rational kernels of the levels. The row $uY$ satisfies these linear conditions, and the required rank minors are nonzero there. Hence some rational $r$ satisfies the conditions with those minors still nonzero. Now $uY'=r$ and every primary reading remains unchanged. Complete $u$ to a basis to obtain four rational coordinates and two further heights.

In either construction a prospective comparison has integral mean in the tetrahedron, so a coordinate is zero and the positive support lies on its face. The binary row $s_i$ on that face still belongs to the evaluation space and is rational. Its signed mean is integral, forcing the positive support onto a single level. There all rational rows of the original support remain available, excluding the comparison. This finishes the theorem. $\square$

## One nonterminal face and three terminal neighbors

Here are two further exclusions without binary assumptions or a mass threshold. Use the same tetrahedral projection, with $F_4$ active and nonterminal and $F_1,F_2,F_3$ terminal. Activity means a projected comparison is possible on the whole face. We use [the spaces of relations](perturbation.md#the-test-on-a-quotient)
$$
 D_S=\ker_{\mathbb Q}p|_S,\quad
 B_S=\operatorname{row}_K((p,Y)|_S)\cap\mathbb Q^S,\quad
 E_S=\ker_{\mathbb Q}B_S,\quad
 A_S=\langle YE_S\rangle_K,\quad
 Z_S=\{d\in D_S\mid Yd=0\}.
$$
All kernels are spaces of column relations. In particular $Z_S\subseteq E_S$. The dimension of $A_S$ is the deficiency. The space of height covectors giving rational readings up to $K$-linear combination and affine correction is its annihilator. The spaces $E_S$ and $A_S$ are increasing under inclusion of label sets, by restriction of rational readings.

By activity the face $F_4$ gains at least one rational row, and by nonterminality its deficiency is at least two. Hence its height rank on projected relations is three, it gains exactly one row, and
$$
                 A_{F_4}=\ker f,\qquad s=fY+\phi(p)
$$
for a nonzero $f$ and a rational row $s$ on $F_4$. Each $A_{F_i}$ for $i\le3$ is zero or a line.

### At most one distinct line outside the plane

**Proposition.** If at most one distinct $A_{F_i}$ is outside $\ker f$, there is an admissible realization with four rational coordinates and two further heights.

Take $z$ on that line with $fz=1$, choosing any such vector when the line is absent. For all active supports $S$ with $A_S\subseteq\ker f$, require that a row $r$ annihilate $E_S$. The row $fY$ satisfies all these rational linear conditions. Set
$$
                     Y'=Y+z(r-fY).
$$
For each of these supports $Y'E_S=YE_S$. Every other active support lies in some face because its projected mean is integral, and therefore has $A_S=Kz$. It too satisfies $Y'E_S\subseteq A_S$. Preserve the rank on every $D_S$ by the open minor tests, possible at $r=fY$ and hence for some rational $r$ in the solution space. The [rank argument](perturbation.md#preserving-the-local-tests) retains all needed rational rows. We have $fY'=r$, as required. $\square$

### One missing corner

**Proposition.** Suppose $A_{F_1},A_{F_2},A_{F_3}$ are distinct lines outside $\ker f$. Suppose the corners $3e_2,3e_4$ have height differences spanning $K^3$, and $3e_3$ is occupied. Then a fully rational realization exists, even if $3e_1$ is absent. Five labels at each of $3e_2,3e_4$ suffice for the two spanning conditions, by the planar cap four.

When $3e_1$ occurs this follows from the [two-large-corner argument](corners.md#a-variant-with-two-large-corners). Assume it is absent. Subtract one affine vector function of $p$ to make chosen representatives at the other three corners zero. Take three independent differences at $3e_4$ as the height basis. On each of $F_1,F_2,F_3$ choose two covectors giving a basis of rational gains modulo the projected coordinates, with affine corrections. They exist because the height rank is three at the common corner and each deficiency is one. The covectors themselves have rational coefficients in this frame, by evaluating on those three differences.

At $3e_2$ the two pairs of covectors from $F_1,F_3$ span the entire dual since the lines $A_{F_1},A_{F_3}$ are distinct. All height differences there are therefore rational, so evaluation on those differences makes $f$ rational as well. Normalize $s$ by a rational scale to have image $\mathbb Z$ on integral projected relations in $F_4$.

We keep each of these rational gain rows exactly, allowing the affine corrections to vary. At any occupied corner the correction on an incident face is fixed rational by its zero representative. On $F_1$ this determines the correction. On the other faces a coefficient of $p_1$ is still free. Thus every correction on those faces is a fixed rational affine function plus a scalar multiple of $p_1$.

On the edge $F_i\cap F_4$, $f$ and the two covectors from $F_i$ form a rational basis, because $A_{F_i}$ lies outside $\ker f$. Solving the three gain equations gives heights of the form
$$
                 Y'_a=q_a+p_1(a)v_i,\qquad q_a\in\mathbb Q^3 ,
$$
where $a$ is a boundary label of $F_4$ and each $v_i$ is linear in the free correction coefficients. On $F_1\cap F_4$ the second term vanishes. Any ambiguities at intersections are harmless since $3e_1$ is absent. Impose the gain equations, zero representatives and $Y'Z_{F_i}=0$ for $i\le3$ as linear equations. Preserve ranks on all subsets of those three faces. These conditions retain every rational row on every such subset. Indeed for $S\subseteq F_i$ with $A_S=0$ one has $E_S\subseteq Z_{F_i}$, and otherwise the gains give $Y'E_S\subseteq A_{F_i}=A_S$. Apply the [rank argument](perturbation.md#preserving-the-local-tests).

Only the centroid of $F_4$ remains. As in the [endpoint construction](tetrahedron3.md#gluing-face-readings-even-at-absent-corners), strictly positive representations on $F_4$ give an open interval of $s$-values avoiding the coset of signed values at the centroid. Its closure contains all attainable values there by mixing with one strictly positive representation. Hence only its two endpoints can need treatment. At each endpoint take the union $J$ of the positive supports for this mean and reading, retaining it if mixed and if a signed representation exists on it. Averaging realizes the endpoint positively on all of $J$. Consequently $s$ is affine in $p$ on $J$, since a small variation along a projected relation cannot change an extreme reading. Admissibility forces an extra rational gain on $J$ and hence $\dim A_J\le1$. The only labels private to $F_4$ are at its centroid. Such a label in $J$ must itself read the endpoint, since it can be separated from the other terms of the average and both parts have the same projected mean. Thus no private label is shared between the two endpoints.

Let $B$ denote the boundary labels of $F_4$. On **every** projected relation $d$ supported on $B$ the formula above gives
$$
        Y'd=\sum_{a\in B}q_a d_a+
          (v_2-v_3)\sum_{a\in B\cap F_2} p_1(a)d_a .
$$
Indeed the total $p_1$ moment vanishes, and the two contributing edges have no shared label with positive $p_1$. This is a rank-one variation on the entire boundary relation space.

For each retained $J$ require $Y'$ to kill $Z_J\cap\mathbb Q^B$, using extension by zero for all label spaces. On $E_J\cap\mathbb Q^B$ require the image rank to be at most its original value, zero or one. Rank zero gives linear equations. At rank one the two-row minors are also linear in the free parameters, since the quadratic part uses the same column $v_2-v_3$ twice. These are rational equations, and we retain a nonzero entry at rank one.

For completeness, the boundary constraints extend to the private labels while preserving all required open ranks. Write $D_\partial=D_J\cap\mathbb Q^B$. The prescribed map on $D_\partial$ lands in $\ker f$ since the primary reading is fixed and affine in $p$ on $J$. Extend it to $D_\partial+Z_J$ by zero on $Z_J$, consistently by the boundary equations. Its restriction to
$$
       E_J\cap(D_\partial+Z_J)=(E_J\cap D_\partial)+Z_J
$$
has rank at most one. If $A_J=0$, then $E_J=Z_J$. Otherwise choose a line in $\ker f$ for the image of $E_J$. At boundary rank one take the line of a retained nonzero boundary column. At rank zero use an arbitrary nonzero vector of $\ker f$ as a parameter for the line. Send a complementary rational basis in $E_J$ to arbitrary multiples of this vector, then complete the map to $D_J$ freely in $\ker f$. This allows the original solution.

To turn the map on relations into heights, choose a rational vector $w$ with $fw=1$. The required row $fY'=s-\phi'(p)$ on $J$ vanishes on $D_J$. Subtract $w(s-\phi'(p))$ from the prescribed boundary heights on $J$ and extend the resulting map into $\ker f$ from $\mathbb Q^{J\cap B}+D_J$ to $\mathbb Q^J$ by a rational basis extension, using the just constructed map on $D_J$. The two prescriptions agree on $D_\partial$. Add $w(s-\phi'(p))$ back. Fill any remaining private labels subject only to the primary row.

This construction uses rational linear parameters followed by polynomial expressions. At the original values all required rank minors on all subsets of the selected sets are nonzero, so one can retain them at rational parameter values. For $S\subseteq J$ the changed image of $E_S$ has dimension at most $\dim A_S$. Indeed if $A_S=0$ we killed $Z_J$, and otherwise the rank bound on $E_J$ suffices. The [kernel argument](perturbation.md#preserving-the-local-tests) only uses this dimension bound together with preservation of rank on $D_S$. Thus all rational rows on those subsets survive. Every prospective comparison lies on a terminal neighbor or on one of the retained endpoint supports. This proves the proposition. $\square$

These two propositions leave arrangements with several exterior lines and too few corner differences, among other cases. The four-binary theorem does not cover arbitrary tetrahedral projections.
