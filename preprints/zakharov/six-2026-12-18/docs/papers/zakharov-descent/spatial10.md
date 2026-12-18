# The pyramid in model 10 has at most 105 labels

The [further pyramid argument](pyramid3.md) lowers this bound to 104.

[Spatial setting and model numbers](spatial.md) · [Straddled lines](spatial2.md#terminal-restrictions-and-binary-levels) · [Simultaneous specialization](triangle.md#rational-specialization-and-supports)

**Claim.** In the spatial setting of a putative six-dimensional failure with full rational projection of dimension three, model 10 has $N\le105$. This written proof uses the [middle-nine lemma](tetrahedron.md#two-tests-on-lines). It has no new Lean verification.

Use nonnegative integer coordinates $x_1,x_2,x_3,z$ with
$$
x_1+x_2+x_3+2z=4.
$$
They give model 10 by dropping $x_3$. Denote by $A,B,h$ the populations at $z=0,1,2$, called the ground, middle and apex. We also use these letters for the corresponding sets of labels. Every projected comparison lies in the ground or a side facet $D_i$ given by $x_i=0$. In fact the mean is integral and nonnegative, and $z,x_1,x_2,x_3$ cannot all be positive.

Assume $N\ge106$. With $X=L(4)$ and $Y=L(5)$ we have $N\ge2Y+1$, $Y\ge2X$, $A,B\le Y$, and $1\le h\le9$. Thus
$$
A,B\ge N-Y-9\ge45,\qquad A-X\ge N-3(N-1)/4-9>18.
$$
In particular $A-X\ge19$. The ground spans its projected plane and has lifted affine dimension five since $A>X$.

## Rationality of the three side facets

We will use a strengthening of the [straddled-line test](spatial2.md#terminal-restrictions-and-binary-levels). A plane containing sites on both sides of a line with at least 21 labels and a site of size at least five on that line is rational. Indeed the plane lifts to affine dimension five. Its full rational projection has some dimension $r$. The labels on the line span its inverse image of dimension $r-1$ since within-site height differences at the large site span all three height directions. The projected line labels give a hollow projection in their generated lattice. A relative interior lattice point would be interior to the entire projected hull by straddling, which is impossible. In lifted dimension four the [specified hollow projection bounds](triangle.md#algebraic-formulation) are 18 for ranks one or two and 20 for rank three. Thus $r=5$. The same argument gives terminality, meaning deficiency at most one, when the line has at least 19 labels.

On a doubled triangle of at least 46 labels, with three free heights, every midpoint carries at most eight. Otherwise the two endpoints together carry at most ten by the middle-nine lemma. Reaching 46 would require all three midpoints to carry nine, but then the three endpoint sums give at most fifteen labels on the vertices in total. Thus each edge carries at least $46-9-8-8=21$. Each vertex carries at least four, and at least two vertices carry five or more.

This gives $B\le51$ in all cases and hence $A\ge106-51-9=46$. We first dispose of $B=45$.

## When the middle carries 45 labels

Here $N\le107$, $X\le26$ and $A\ge52$. Every middle edge carries at least 19. Otherwise its three complementary sites must carry nine each. They consist of one vertex and two incident midpoints, forcing each of the other vertices to carry at most one. This costs too much to reach 45. Some middle edge carries at least 21 because the edge masses sum to twice 45 minus the midpoint total, hence at least 63.

Select each $D_i$ meeting the ground. It is terminal by the straddled-line test, and rational for an edge of size at least 21. For each $D_i$ missing the ground, select just its middle edge, with the same bounds by the line test. Comparisons on such a $D_i$ cannot mix the middle with the apex. The apex is covered by a selected side since the interior of the ground has just three sites. Thus the sides contribute at most two proper coefficient planes.

If $A$ is terminal, there are at most three such planes in all and they admit common rational coordinates. If its full rational projection has rank two, it is hollow. A doubled triangle is impossible by the preceding 51 bound, and in width one both lines carry at least $A-X\ge26$ and are rational.

It remains to consider a ground with full rational projection of rank three. Its projected sites and lines cost four and nine respectively since two free heights remain. We claim that all comparisons surviving this projection are covered by rational restrictions. Use the [classification and counts at mass 52](tetrahedron.md#no-active-facet-can-have-deficiency-two-or-more), which apply to the rank-three projection before mapping back to the ground.

* In width one each plane costs at most $X$, so each has at least 26 and is rational. A doubled-triangle quotient costs at most 51 by the same middle-nine argument, since the three positions of each edge lift to a plane in the rank-three projection and thus to affine dimension at most four.
* There are at least thirteen occupied projected points. The bounded-model covers leave only models 8 and 10. In model 10, the plane $z=1$ in that model costs at most eighteen by the doubled-triangle count in lifted dimension four, and the apex costs at most four. Its ground plane would then carry at least 30, exceeding $X$.
* In model 8, the [exact three- and four-entry tests](tetrahedron.md#model-8-within-a-facet) leave 83 tables at 52 and four at 53, each with every mass at most three. Thus outside each tetrahedral face the ten sites carry at most 30. Every face carries at least 22 and is rational. Each projected comparison lies on such a face.

In all cases simultaneous specialization applies. In the last case select $A$ itself to preserve its rank-three projection, together with its rational covering sets. Its coefficient line and the two possible side planes admit rational coordinates. For two distinct planes take their intersection as a coordinate axis and complete it by one vector in each plane. Diagonal scaling makes the coefficients of a generator of the extra line zero or one. The same construction works with fewer planes. This yields a rational admissible array, contradicting $N>L(6)$.

## Common coordinates when the middle carries at least 46

Now $B\ge46$. If $D_i$ meets the ground, it is rational by the preceding test on the middle edge. If it misses the ground, its middle edge is still rational by the [heavy-line argument](spatial.md#rationality-from-lines). These three rational restrictions have connected intersections through the middle vertices carrying at least five. Hence one choice of basis in the height space $K^3$, where $K=\overline{\mathbb Q}$, makes all height evaluations on rational base relations rational on each restriction. Here a base relation is an affine dependence of the projected positions, including differences at one position.

Subtract an affine function of the projection interpolating one label at each middle vertex and at the apex. All middle heights are now rational by the edge relations. Whenever $D_i$ meets the ground, its two middle vertices and apex span that projected facet, so all its heights are rational too. This makes the entire exterior of $A$ and the entire boundary of $A$ rational in a single frame. In particular all three $D_i$ are rational.

## Three lines inside the ground

If $A$ is terminal, simultaneous specialization on the four facets suffices. Only $A$ can contribute a proper coefficient space, and a single subspace admits rational coordinates. If the full rational projection of $A$ has dimension two, it is hollow in its generated lattice. In the width-one case each of two parallel lines carries at least $A-X\ge19$ and is terminal. In the doubled-triangle case each edge is rational by the same 46-label count and line bound. Any comparison in $A$ lies on a single line in the former case or a single edge in the latter. The two possible proper coefficient planes in three dimensions admit a common rational basis. Again simultaneous specialization gives a rational admissible array of impossible size.

We may therefore assume that $A$ has precisely one additional rational reading $s$ modulo its projected plane. Scale $s$ to make the image of all integral base relations on $A$ precisely $\mathbb Z$. The image before scaling is a nonzero finitely generated subgroup of $\mathbb Q$ since $s$ is independent of the projected rows.

Use the following names for populations and positions in the ground, where $i,j,k$ are distinct and $e_i$ are the three coordinate vectors.
$$
a_i=4e_i,\quad b_{ij}=3e_i+e_j,\quad
c_i=2e_j+2e_k,\quad d_i=2e_i+e_j+e_k .
$$
Use $a,b,c,d$ for their respective population sums. The first three types constitute the ground boundary, with at least $A-27\ge19$ labels. Its occupied sites span the projected plane. Otherwise there are at least three distinct collinear boundary sites, all on one edge. The corresponding $D_i$ costs at most $Y$, and outside it there are at most 27 ground interior labels and 25 middle labels. This contradicts $N-Y\ge53$.

The heights on base relations of the ground boundary have rank at most two. Indeed, write $s=f(p)+\ell u$ using an affine correction $f$ and a nonzero height covector $\ell$. At rank three the rational boundary heights $u$ force $\ell$ to have rational coefficients by evaluation on three independent relations. The spanning positions then force $f$ to be rational on the ground. Thus $\ell u$ is rational there and throughout the known exterior, contradicting the full global rational projection.

Consequently each boundary position carries at most four, and each ground edge at most nine, by the lifted dimension bounds two and three. Write $E_i$ for the population on $x_i=0$ in the ground. Then
$$
2a+b+c=\sum E_i\le27,\qquad d\ge19+a.
$$
In particular every $d_i$ is occupied and every $E_i$ is positive since the boundary has at least nineteen labels. The ground line $x_i=1$ has population
$$
T_i=d-d_i+b_{ji}+b_{ki}.
$$
It is straddled by the opposite edge and $d_i$. If $T_i\ge19$, one of its four positions carries at least five and the straddled-line test makes $A$ terminal, impossible. Hence
$$
2d+b=\sum T_i\le54,\qquad
2A=\sum E_i+\sum T_i+c\le81+c.
$$
Since $c\le12$, this forces $A=46$, $c\ge11$ and $\sum E_i\ge26$. Every $c_i$ carries at least three.

For each $i$ there is an occupied ground position with $x_i>2$. Otherwise $a_i,b_{ij},b_{ik}$ all vanish and
$$
17\le E_j+E_k=a+b_{ji}+b_{ki}+c_j+c_k.
$$
Then $d_i=d+b_{ji}+b_{ki}-T_i\ge 19+17-8-18=10$, impossible. Thus $d_i$ is interior even to the hull of the occupied boundary. It is the midpoint of $c_j,c_k$, and the two sides of that line contain $c_i$ and a position with $x_i>2$.

## A binary reading on the entire ground

At a fixed $d_i$ the closed interval of possible $s$-values over all convex representations of that point has length at most one. Its open interior is obtained using all labels positively, by mixing with a strictly positive representation and adjusting the mean value of $s$. Signed representations give a translate of $\mathbb Z$ since $d_i$ is occupied. An intersection of this translate with the open interval contradicts admissibility on $A$. In particular each $d_i$ has at most two values of $s$, each carrying at most four labels by the planar cap. Thus $d_i\le8$.

First suppose $s$ varies at each $c_i$. Each such range has length at least one, since within-site differences are integral. The average of the two ranges at $c_j,c_k$ lies in the interval at $d_i$. Thus all three ranges have length exactly one. Subtract the affine function giving their minima. The three $c_i$ now have values zero and one, and each $d_i$ has interval $[0,1]$. In particular the signed coset at $d_i$ must be $\mathbb Z$.

Every label beyond the triangle of the $c_i$ has some $x_i>2$. Its position can enter a convex representation of $d_i$ with positive weight, the other positions being among the $c$'s. Indeed subtracting a small positive weight of that position and renormalizing moves $d_i$ inside their triangle. A reading outside $[0,1]$ would thus give a value outside the interval at $d_i$, by taking the other readings all zero or all one. The readings are integral everywhere since the $c_i,d_i$ generate the entire ground lattice by integer affine combinations. For example $a_i=c_j+c_k-c_i$ and $b_{jk}=d_i+c_i-c_j$. Integrality transfers to every occupied label by the normalization on base relations.

It remains to consider $s$ constant at some $c_i$. Three labels at that site give two independent height differences by the one-dimensional cap of two. They span the boundary heights on base relations by the rank bound above. Hence $s$ is affine on the entire boundary, and we subtract that rational affine function.

We check that this boundary itself generates the ground lattice. At least two edges carry positions of type $b$. Indeed $d\le24$ implies $a\le5$. If two edges carry no such position, their combined mass is at most $a+a_i+8$ for their common vertex $a_i$. Their mass is at least 17, so $a=5$ and $d=24$. All $d_i$ then have eight. This forces each $b_{jk}\le2$ by $T_k\le18$, but the single remaining edge must carry $b=46-a-c-d\ge5$, impossible. The three $c$'s generate the sublattice of even differences, and the $b$'s on two different edges give distinct nonzero classes modulo two, which generate the quotient.

Thus $s$ is integral everywhere and zero on the boundary. Each $d_i$ has zero in its interval and all its readings in $\{-1,0,1\}$. Opposite signs cannot occur. If one $d_i$ has a positive reading, a negative reading anywhere could enter a representation of this $d_i$ with small positive weight and the rest on the boundary since $d_i$ is interior to the boundary hull. Its interval would have length greater than one. After possibly negating $s$, the reading is binary again.

In both cases each level has lifted affine dimension at most four and therefore at most $X$ labels. Each consequently carries at least $A-X\ge19$ and is terminal. Select $A$, its two levels and all side facets. The level coefficient spaces contain the coefficient line of $A$, so they admit common rational coordinates by choosing a basis on this line and normalizing at most two lines in the quotient. Simultaneous specialization preserves $s$ on $A$ and all rational rows on every subset of each terminal set. A comparison on $A$ must use only one level by the binary reading. This excludes all projected comparisons and gives a rational admissible array of size $N>L(6)$, the final contradiction. $\square$

## A local bound of 50

Here is a separate statement for the same pyramid with **two** remaining height coordinates. Suppose an admissible algebraic array has full rational projection of affine dimension three contained in model 10, and lifted affine dimension at most five. Then its mass $n$ is at most **50**. This argument uses the [line profiles at nine](tetrahedron.md#model-8-within-a-facet) and does not need middle-nine.

First, a planar restriction straddling a line with three labels at each of three equally spaced positions is rational. The line already has the maximum possible nine labels. The plane lifts to affine dimension four since three labels at one site span two height directions. In its full rational projection of dimension $r$, the line labels therefore span the entire inverse image of the line, of dimension $r-1$. As in the straddled-line test, they have a hollow projection there. Rank $r=2$ is impossible because the line has three positions. At $r=3$ the projection of the nine labels is a hollow polygon in its generated lattice, with at most two labels per site and four per line since one free coordinate remains. Width one would cost eight. In a doubled triangle the sum of the three edge loads is at most twelve and equals nine plus the vertex total. Thus each midpoint has two labels and each vertex one. The integral parameter with values $0,1,2$ on the original line is integral affine in the generated lattice. Its values at the triangle vertices are congruent modulo two and attain both extrema. Hence one extreme has just one label, contradicting the three original loads. This leaves $r=4$, as claimed.

Use $A,B,h,a_i,b_{ij},c_i,d_i,E_i,T_i$ as above. In the middle write $u_i$ for the vertex $2e_i$ and $v_i$ for its opposite midpoint $e_j+e_k$, using the letters also for their populations. A site costs four, a line nine. Suppose $n\ge51$. Put
$$
Q=\sum_i c_i+2(B+h).
$$
Since $2A=\sum_i(E_i+T_i+c_i)$ we obtain
$$
48\le Q,\qquad \sum_i(9-E_i)+\sum_i(9-T_i)=54+Q-2n\le Q-48.
$$

Here is the complete ten-entry count. Sort $c_1\le c_2\le c_3$ by permuting the three axes. Range each entry of $(h,c_1,c_2,c_3,u_1,u_2,u_3,v_1,v_2,v_3)$ from zero through four, without any further symmetry reduction. For every $i$ test the triples
$$
(u_j,v_i,u_k),\qquad(c_i,v_i,h).
$$
Require sum at most nine and at nine require $144,333,441$. The second triple lies on the line from the ground midpoint to the apex. Compute $Q$ using $B=\sum_i(u_i+v_i)$. The counts use only these six tests.

| $h$ | Maximum $Q$ | Count at $Q\ge48$ | Of these, count at $\sum c_i\le9$ |
|---:|---:|---:|---:|
| 0 | 48 | 8 | 0 |
| 1 | 50 | 98 | 0 |
| 2 | 49 | 3 | 2 |
| 3 | 51 | 20 | 19 |
| 4 | 48 | 1 | 1 |

For the entries with $\sum c_i\ge10$ and $Q\ge48$, the largest $Q$ for $c_1c_2c_3=244,334,344,444$ is respectively $48,48,49,50$. These entries all fail. Indeed the triples $(c_j,d_i,c_k)$ satisfy the same test. At $244$ this gives $d_1=0$ and $d_2,d_3\le2$. At $334$ we have $d_1,d_2\le1$. At $344$ and $444$ all $d_i\le1$. A line $T_i$ has the ordered positions $(b_{ji},d_j,d_k,b_{ki})$. The [four-entry test at nine](tetrahedron.md#model-8-within-a-facet) allows neither two internal loads at most one each, nor an internal zero with the other internal load at most two. Thus at $244$ or $334$ at least one $T_i$ costs at most eight, and at $344$ or $444$ all three do. This exceeds the allowed total deficit in each case.

The 22 remaining entries of the same count have the following description, with only the indicated permutations of $u,v$ allowed.

| $h$ | $c_1c_2c_3$ | $u_1u_2u_3$ | $v_1v_2v_3$ | Count |
|---:|---|---|---|---:|
| 2 | $233,333$ | $333$ | $333$ | 2 |
| 3 | $033,123,133,222,223,233,333$ | $333$ | $333$ | 7 |
| 3 | $233,333$ | any permutation of $233$ | $333$ | 6 |
| 3 | $233,333$ | $333$ | any permutation of $233$ | 6 |
| 4 | $114$ | $441$ | $440$ | 1 |

The ground is rational since $A\ge51-18-4=29$ and a restriction of lifted dimension at most four with at least 21 labels is rational. Here $B\le18$ follows also from the displayed list. Every $E_i\ge6$ by the deficit inequality.

In the first two rows each $D_i$ has middle line $333$, straddled by its ground edge and apex, so is rational. In the third row at least two $D_i$ have $(c_i,v_i,h)=333$, straddled by their two middle vertices. In the fourth row at least two have middle line $333$ as before. In the last row $Q=48$, so every $E_i=9$. Each $D_i$ has at least $9+8+4=21$ and is rational.

Choose two rational side facets. Each meets the rational ground in a projected edge with at least six labels. Heights on rational base relations of that edge have rank two, since rank at most one would give lifted dimension at most two, costing four. Thus the rational frames on the three restrictions agree after a single height basis change, by the [same relation argument as for heavy lines](spatial.md#rationality-from-lines). Subtract an affine function of the projection interpolating one label at each of three noncollinear ground sites and at the apex. Now every label on the ground and on the chosen facets has rational heights. Indeed each chosen edge has two distinct occupied sites, which together with the apex span its facet.

The only possibly unknown site is the middle midpoint of the remaining side. If it is empty, all heights are rational. Otherwise its middle line admits a projected comparison on all labels at this midpoint. The endpoints are occupied and one has at least three labels by the table. A further rational reading is therefore required by admissibility, and its height coefficient is rational by evaluation on two independent differences at the known larger endpoint. Its affine correction is rational along the line by evaluation at both endpoints. Consequently a nonzero rational combination of the two corrected heights is rational everywhere. This contradicts full rational projection dimension three and proves the local bound. $\square$
