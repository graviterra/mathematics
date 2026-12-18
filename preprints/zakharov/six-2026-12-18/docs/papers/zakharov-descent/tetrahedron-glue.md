# Two face centers and their common edge

[Spatial setting](spatial.md) · [Tetrahedral faces](tetrahedron3.md) · [Two terminal sets with fixed entries](pyramid3.md#two-overlapping-terminal-sets-with-fixed-entries)

This gives a replacement test with **no mass threshold**. In the case of coincident primary directions it uses the shape of the projection on just the common edge. The argument permits missing centroids, unequal populations and nonbinary readings on the faces.

## Statement

Use an admissible array with rational projection $p$ into the twenty integral positions in $3\Delta_3$ and three further heights $u$ over $K=\overline{\mathbb Q}$. Include constants in all projected row spaces. Throughout this note an **active face** is one whose occupied positions span its triangular plane and which admits a projected comparison positive on all its labels, with a signed integral representation on the same labels. Let $A,B$ be two active nonterminal faces. The comparison mean must be the corresponding face centroid. Each face has precisely one extra rational reading modulo the projection, since activity forces a gain and nonterminality leaves deficiency at least two. Write the readings as
$$
 s_A=f_A u+\phi_A(p),\qquad s_B=f_B u+\phi_B(p).
$$
Assume the two other faces $C,D$ are rational, meaning their rational evaluation rows span their full evaluation spaces. Write $E=A\cap B$ and $R=C\cup D$. The two vertices of the edge $E$ have parameters $t=0,3$. The private positions of this edge have $t=1,2$. Empty positions are allowed.

**Distinct primary directions.** If $f_A,f_B$ are independent, the array admits a rational hollow lift with the original positions and populations.

**Coincident primary directions.** Assume $f_A,f_B$ proportional and the following conditions.

* One height basis and affine correction make $u$ rational on $R$. For example, this holds if the common edge of $C,D$ has at least ten labels, by [transport on lines](spatial.md#rationality-from-lines). The two affine corrections can then be matched along this edge since it has two occupied positions.
* If the two old edge vertices occur and $s_A$ is affine in $t$ along $E$, no further hypothesis is needed. This is the [affine case](#a-primary-reading-affine-on-the-edge). Otherwise suppose the projection $(t,s_A)$ on $E$ has dimension two. The readings on $A,B$ can then be scaled and adjusted to give one primary reading $s$ on their union, as shown below.

In dimension two on the edge write $P=(1,p,s)$ on $A\cup B$. Use two rational combinations $U$ of the three heights complementary to the common height direction of $s$. Put $R_0=R\cap(A\cup B)$. Either of the following two tests suffices for a rational hollow lift of the same positions and populations.

1. The polygon of $(t,s)$ on $E$ has no interior point of its generated affine lattice. At each occupied private position of the edge its closed vertical section has positive length. If a private position is an extreme abscissa, require also that the readings there take just two distinct values. Both conditions on private positions are automatic when the two old vertices occur.
2. The polygon does have an interior point of that lattice. On $E$ take a nonzero covector $g$ giving an extra rational reading $gU+\psi P$ beyond $P$. Require that some choice of the correction makes this row rational also on $R_0$. The correction is allowed to vary provided the row remains rational on $E$. The weaker [per-support test](#testing-the-correction-separately) below also suffices.

The second test is linear algebra over the given number field. A sufficient condition for it is that the two edge vertices together span $P|_E$ and the residual heights on $P$-relations at those vertices span the full residual plane. In particular this holds when both vertices occur and one has at least five labels. Indeed at that vertex the three height differences span three-space, so fixing the primary leaves rank two on its relations. The rational differences there identify $g$ as rational by evaluation. The spanning vertices then identify the affine correction modulo a row vanishing on $E$, so a rational correction suffices.

These tests do not settle arbitrary tetrahedral projections.

## Reducing to terminal restrictions

For an active face use the attainable interval of $s_A$ or $s_B$ at its centroid. Positive weights on the whole face realize every point in the open interval. Indeed the centroid is interior in the base, and one can average representations with a strictly positive one and adjust the reading. The open interval contains no value of a signed integral affine representation there, by admissibility and the face's single gain. Thus only the lower and upper endpoints can occur in comparisons surviving the primary reading.

For any endpoint take the set of all labels usable with positive weight in a representation of this mean and reading. Averaging gives one representation positive on the whole set. Keep this set when it is mixed and the indicated mean and reading have a signed representation on it. This procedure covers comparisons even at absent labels. Each kept set is terminal. Indeed the primary reading is affine in $p$ there, since variation on a projected relation in either direction at a strictly positive representation cannot change an extreme value. The set gains another rational row by activity and has at most two residual heights. Its coefficient space in the dual of the three heights contains the primary line and is either a plane or the whole space. The two centroid groups in these supports are disjoint.

Every projected comparison away from the two centroids lies in $C,D$ or $E$, since an integral nonnegative quadruple of sum three has a zero coordinate, and a face has no other integral point off its three edges.

Suppose first the primary directions are distinct. The coefficient space of $E$ contains both, so $E$ is terminal and any proper plane there is their span. Choose the first two vectors of a dual basis to be $f_A,f_B$, and the third to be $h$. Besides their common plane the planes through $f_A$ have generators $f_A,h+a f_B$, and those through $f_B$ have generators $f_B,h+b f_A$. Independent rescalings of the first two vectors and addition of their multiples to $h$ effect independent affine changes in $a$ and $b$. Each list has at most two entries, so both can be made rational. [Simultaneous specialization](triangle.md#rational-specialization-and-supports) on the faces, the edge and the kept endpoint sets proves the assertion.

Suppose now the directions coincide and $(t,s_A)$ has rank two. Then some rational relation of the projected edge positions has nonzero $s_A$-value. Evaluating both readings there shows their ratio of height coefficients is rational. Scale to equality. On the common edge the two corrections differ by a rational-valued affine row. The occupied positions span the edge, so subtracting a rational projected row on one face aligns the corrections there. They now extend to one affine correction, giving $s=f u+\phi(p)$ on $A\cup B$. This alignment also orients the two face intervals consistently.

It suffices to make the two rows $U$ rational on $A\cup B$, keeping them fixed on $R_0$, and to exclude every remaining comparison there on $(P,U')$. Indeed one can choose rational coefficients $f',\phi'$ satisfying $s=f'u+\phi'(p)$ on $R_0$, with $f'$ still complementary to the two fixed combinations defining $U$. This is a rational linear system and an open determinant witnessed by $f,\phi$. Invert these coordinates using $s,U'$ on both faces. This keeps $u$ exactly on $R_0$. Leave $R$ unchanged. The result is rational and all projected comparisons are excluded.

## A terminal set on the entire edge

In test 2 the interior lattice point has a positive representation on all edge labels and a signed integral one, so $E$ gains a row beyond $P$. It is terminal and the required $g$ exists before imposing the correction condition. Write $x=gU+\psi P$ rational on $E\cup R_0$ by that condition. Take $y$ to be a rational linear combination of $U$ independent of $g$. Keep $x$ fixed on $E$ and both rows fixed on $R_0$.

Impose the rational lifted kernel of $E$ and the open rank conditions on it and all subsets as in [the two-set lemma](pyramid3.md#two-overlapping-terminal-sets-with-fixed-entries). With $x$ fixed this recovers every needed rational row there. The other terminal sets, at the centroids, are disjoint outside $E\cup R_0$. On each impose the rational lifted kernel and open ranks. If a primary equation is required for a terminal set, a direction parallel to $x$ gives linear constraints. Otherwise use
$$
 y+a x=\alpha r+bP,\qquad \alpha\ne0,
$$
where $r$ is its prescribed rational gain. The equation on the intersection with $E\cup R_0$ is linear since $x$ is fixed and rational there. Use the linear kernel equations to extend $x$ to the private centroid labels, then define $y$ there by the display. This automatically gives zero on every required kernel element. If no primary equation is needed, extend by the linear kernel equations alone. The original witness satisfies all these constraints, so rational parameters retain all the open ranks. Inverting the change from $U$ to $x,y$ while keeping $U$ unchanged on $R_0$ is possible by the same linear system and determinant argument used for $s$. This proves test 2.

## A hollow edge polygon

We prove test 1. At $t=1,2$ on the edge use the same maximal positive supports with a signed test, now for $(t,s)$ at the lower and upper endpoints of each nonempty vertical section. There are no other means to test. At an interior abscissa the open vertical interval belongs to the polygon interior. At an extreme abscissa that is a private position, the vertical interval can instead be a boundary edge. By hypothesis the two attained readings there are its two ends, so no signed representation on that vertical segment gives a strictly intermediate value.

Work on the lower endpoints first. A centroid support of this sign can use a private edge label only at the lower endpoint over its position, since replacing that label by a combination of smaller reading at the same position would decrease the attainable face minimum. The same argument applies to edge supports. The upper half uses disjoint private labels since the vertical sections at occupied private positions have positive length. Different face centroids are private, and $R_0$ is fixed. Thus we may handle the two signs independently.

Discard supports contained in others. If a centroid support meets an edge support at a private position $r$, the latter support cannot be the one with mean $r$. Otherwise substituting positive representations at $r$ gives containment in that centroid support. Consequently this edge support is at the other private position $q$. Two remaining edge supports cannot meet each other privately, by the same substitution. If a private position is used on both a centroid support and an edge support then every use of that position includes its whole endpoint group, by redistribution.

In particular the two centroid supports can be handled together by the [two-set lemma](pyramid3.md#two-overlapping-terminal-sets-with-fixed-entries) unless an edge support meets them privately. If there is such a meeting at $r$, the edge support at $q$ is the only additional one meeting the centroid supports privately. The support at $r$ would already have been discarded. No centroid support can then use the group at $q$. Thus the only unfixed labels shared among the three sets are those of the one group at $r$. Furthermore the edge support at $q$ uses at most one of the old edge vertices. If it used both, $r$ would be in the relative interior of its segment in $(t,s)$, since every lower support lies on a nonvertical supporting line. Its positive support would contain the one at $q$, giving the discarded containment again. After deleting the private $q$ labels, the edge support therefore has no projected relation involving a nonzero total coefficient at $r$. Apply the three-set lemma below. All remaining sets are disjoint on unfixed labels and can be filled independently.

## Three terminal sets meeting at one projected position

Let $P$ be rational, including constants, and $U$ two remaining heights. Some labels already have rational heights which must be fixed. Take any finite list of terminal sets. Suppose every label outside the fixed ones that occurs in at least two sets is in a group $Q$ at one projected position. Assume each set under consideration contains all of $Q$. All other unfixed labels are private. On all but at most two of the sets, after deleting their private labels, suppose every projected relation has total coefficient zero on $Q$. This includes the case of three sets used above.

**Lemma.** One can give these terminal sets rational heights, agreeing on overlaps, retaining every rational row on all their subsets and keeping the fixed entries.

Use the equations in [the two-set proof](pyramid3.md#two-overlapping-terminal-sets-with-fixed-entries). On each set impose its rational full kernel, and when it has deficiency one and two height dimensions modulo $P$, impose one gain equation
$$
 \ell_i U' d=r_i d \qquad(d\in D_i=\ker_{\mathbb Q}P|_i).
$$
Here $r_i$ is a rational row and $\ell_i$ is a variable nonzero covector. Equivalently one may allow a nonzero multiplier on the right. Keep all the open rank tests. In this proof it is enough to give rational functions with rational coefficients attaining the original solution at some parameters over $K$. Then nonzero denominators and all required minors persist at a rational choice of those parameters.

First discard the private entries temporarily. On each set keep exactly these equations on relations supported on its remaining labels. This elimination is exact. On the quotient of $D_i$ by the required rational full kernel the height map is already prescribed on the image of the remaining relations, consistently by the imposed equations. The prescribed gain kills the kernel and so descends to this quotient. Extend on a fixed rational complement, with at most one scalar equation per new vector. A nonzero component of $\ell_i$ provides a pivot. Equivalently one extends the two height rows on the sum of the remaining label space and $D_i$, then to all labels of the set. All choices are rational functions through the original solution.

If only two covectors are needed, the two-set proof applies including all the linear kernel constraints. If all the covectors are parallel use one covector with separate nonzero multipliers. The same proof applies to the summed compatibility equation on the direct sum of the relation spaces.

For at least three labels in $Q$, its differences have rank two by the cap of two in affine dimension one. With two independent gain covectors, use these as coordinates. Each takes rational values on the differences of $Q$, so every other gain covector has rational coordinates in this basis too. Treat the invertible change of coordinates on the original fixed heights as a variable two-by-two matrix. In the transformed coordinates all required equations are now linear over $\mathbb Q$, and the determinant is open. Invert the resulting rational change on the entire solution. This case does not require the assumption about total coefficients.

There remain at most two unfixed heights in $Q$, each a vector in $K^2$. After the private elimination, the kernel equations are rational affine equations with the same coefficient matrix in both coordinates. If they leave at most one free vector $v$, all the equations can be solved as follows. On each set the gain must have fixed rational values on a rational subspace $H_i$ of the plane and possibly one more value
$$
 \ell_i(v-w_i)=b_i
$$
with $w_i,b_i$ rational. This follows by row reduction on the scalar coefficient of $v$. If originally $v-w_i\in (H_i)_K$, impose this membership and the indicated value under the fixed functional on $H_i$, linear equations on $v$. Otherwise keep nonmembership open and extend by a pivot using $v-w_i$. Thus the allowed $v$ is obtained from a rational affine subspace and open tests, and the covectors extend by rational functions. This proves the assertion in this case.

Finally suppose the two heights are free. Write them as $X,X+v$. On each set the gain equation consists of prescribed values on a rational subspace $H_i$ from the fixed labels, a value $\ell_i v=\beta_i$ on the difference, and possibly
$$
 \ell_i(X-w_i)=b_i .
$$
Indeed subtracting the difference relation leaves just the total coefficient at $Q$, which can be normalized to one if nonzero. At most two sets have the last equation by hypothesis. For each set without it apply the preceding one-vector argument on $v$. This puts $v$ in a rational affine space $L$ with open conditions. The corresponding covectors can be reconstructed from $v$ and free parameters.

If the two sets with an $X$ equation have independent covectors at the original solution, or there is only one such set, first apply the one-vector argument to all equations except those on $X$. Then solve for $X$ by the independent equations. If the two covectors are parallel, write them as one covector $\ell$ with separate nonzero multipliers $\alpha_i$ on every prescribed value. Impose the prescribed restrictions on $H_i$ and the two linear equations
$$
 \alpha_1\beta_1=\alpha_2\beta_2,
 \qquad
 \ell w_1+\alpha_1 b_1=\ell w_2+\alpha_2 b_2 .
$$
The remaining task on $v\in L$ is $\ell v=\alpha_1\beta_1$. If $\ell$ originally does not annihilate the translation space of $L$, solve by this pivot. Otherwise impose annihilation and $\ell v_0=\alpha_1\beta_1$ for a rational $v_0\in L$, all linear, then take $v$ freely in $L$. One equation determines a component of $X$. This parametrization reaches the original witness, proving the lemma. $\square$

## A primary reading affine on the edge

Suppose the two old edge vertices occur, $f_A,f_B$ are proportional and $s_A$ is affine in the edge position. So is $s_B$. Subtract rational projected rows separately to make each zero on $E$. Use $P_A=(1,p,s_A)$ and $P_B=(1,p,s_B)$ on the two faces, with the same two rational combinations $U$ of heights complementary to the common primary direction. These projections agree on $E$.

Here the original height covectors can differ by an irrational multiplier. The inversion argument still works. On $R_0$ solve
$$
 f'u+\phi'_i(p)=\alpha_i s_i,\qquad
 \alpha_i\ne0,\quad i=A,B
$$
on the respective face, with the same unknown $f'$ and separate scales and corrections. This rational linear system and the complementary determinant have an algebraic solution by proportionality. The corrections agree at both edge vertices and hence throughout the edge. After rational specialization, the reconstruction from the two residual heights and scaled primary reading agrees on $E$ and preserves all the original exterior labels.

Every centroid endpoint support using a private edge label contains the whole edge. Indeed that position with reading zero is strictly between the two occupied vertices with reading zero. It has a positive representation with every edge label, by first inserting small positive weights and then correcting on the two vertices. Substitute into any representation using it. A centroid support not involving the private edge labels has only its own center labels free and can be filled separately by the fixed-entry lemma.

If there are private edge labels, $E$ itself has a comparison on its full projection $P_A|_E=P_B|_E$ in the sense of a positive and a signed representation, by the same argument with the private label as signed mean. Thus it is terminal for the residual problem. Include it in the remaining list of terminal sets, all of which contain $E$. Preserve their rational lifted kernels, gains and ranks as in the preceding lemma, using the projections of their respective faces. These linear-kernel arguments also work with a separate rational projection per set.

If the two residual heights have rank two on the projected relations of $E$, use the argument for a large common group in the three-set lemma. Two independent primary covectors of the terminal sets give rational values on these same relations, so **all** their gain covectors have rational coordinates in that basis. The change of basis on the fixed labels is a matrix of variables. All equations in the new coordinates are linear with determinant and rank tests open. If the needed covectors are all parallel, the common-covector construction applies to the direct sum of all their relation spaces.

Otherwise the height rank on these relations is one, since activity forces a gain. The edge is itself rational. After eliminating the private centroid entries, imposing the rational kernel of $E$ leaves at most one free vector in the two residual heights. Indeed representatives at the two edge vertices are fixed and span the projected edge, and the projected relation space modulo its lifted kernel is one-dimensional. Additional kernel equations can only reduce this freedom. Apply the one-vector argument in the three-set lemma, which allows arbitrarily many covectors. The resulting rational heights and the inverse construction give the lift. $\square$

## Testing the correction separately

In test 2 it suffices to use **only the shared labels of each retained centroid endpoint support**, with a separate scale and affine correction on each. For the chosen covector $g$ let $x_E=gU+\psi_E P$ be rational on $E$. For each endpoint support $J$ put
$$
 S_J=J\cap(E\cup R_0).
$$
It suffices that the values $gU d$ for rational $d\in\ker(P|_{S_J})$ have rational span of dimension at most one. This is automatic if the projected nullity on $S_J$ is at most one. In general the condition is equivalent to the existence of $\delta_J\ne0$, an affine correction $\psi_J$ and rational values $x_J$ on $S_J$ with
$$
 gU+\psi_J P=\delta_J x_J .
$$
Indeed divide the functional on the rational kernel by a generator of its rational image, or one when it vanishes. Extend that rational functional to a rational row on $S_J$ and absorb the discrepancy by the projected coordinates.

Choose the same rational complement $y$ as in test 2. On $E$ use $x_E,y$. On each $J$ use $x_J,y$, extending the defining formula for $x_J$ to the original private labels before specialization. On shared labels the respective first coordinates are all fixed rational numbers. Solve for the remaining entries by exactly the linear equations and rank tests of test 2. Different first coordinates cause no problem since only the second coordinate needs to be solved across sets.

For reconstruction keep $U$ fixed on $R_0$. Solve for new coefficients $g',\psi'_E,\psi'_J,\delta'_J$ by requiring the two displayed forms of the first coordinate on the fixed labels of their respective sets and
$$
 (\psi'_J-\psi'_E)P=\delta'_J x_J-x_E\qquad\text{on }J\cap E.
$$
This is a rational linear system. Keep each scale nonzero and $g'$ independent of the fixed covector for $y$. The original coefficients witness these conditions. The inverse changes of coordinates now agree on every overlap. This proves the weaker test.


### Allowing two further directions

Call a centroid support exceptional here if the rational span in the preceding test has dimension at least two. Rational supports need no mark. For a support of deficiency one let its mark be the line of its rational gain covector in the dual of the two residual heights, when such a gain is necessary. The following weaker hypothesis suffices.

**The exceptional supports have at most two distinct marks other than $Kg$.**

Choose a second covector $h$ independent of $g$ so all the exceptional marks have rational coordinates in the basis $g,h$. This is possible for at most three lines of the plane, keeping $g$ fixed by choice of scale for $h$. Use global coordinates
$$
 x=gU+\psi_E P,\qquad y=hU .
$$
Now $y$ need not be rational on $R_0$ before specialization. Instead impose the following linear conditions, allowing the matrix with rows $g,h$ and the correction $\psi_E$ to vary.

* Keep $x=x_E$ on $E$. On $R_0$ impose the two displayed equations with the original rational $U$ there as constants. On $E$ keep the kernel and ranks as before.
* On each exceptional support use the global $x,y$. Impose the rational lifted kernel and open ranks. When needed impose $a x+b y=\alpha r+\phi P$ for the rational direction $(a,b)$ chosen above, its original rational gain $r$, a variable nonzero scale and a variable projected correction. These constraints are linear apart from the open tests.
* For each other support use its local first coordinate $x_J$, fixed rational on $S_J$, together with the same $y$. Impose
$$
 x+\eta_J P=\delta_J x_J\qquad\text{on }S_J,
$$
with a variable correction and nonzero scale. The right hand side is linear because the local first coordinate is fixed there. On that support solve the kernel and gain equations as in test 2. The equations on shared labels are linear even with $y$ variable. On its private labels the global $x$ can be defined from the last display **after** specialization, because it occurs nowhere else.

This system and the open tests, including invertibility of the two-by-two matrix, admit the original witness. All private extensions use the linear kernel equations and the rational parametrizations above. Invert the resulting rational change on the whole union. The original entries on $R_0$ are recovered exactly. Thus an obstruction left by these tests in the interior case requires at least three distinct exceptional marks other than the selected edge mark.

## A cross edge must have full height rank at 97

This independent counting step uses [middle-nine and the line test](tetrahedron.md#two-tests-on-lines). Again $A,B$ are active nonterminal faces. No assumption on the other two faces is needed for this count. Call the four edges joining one vertex of $E$ to one vertex of the opposite edge the cross edges. At mass $N\ge97$ **at least one cross edge has height rank three on projected relations**.

Suppose otherwise. Each cross edge costs at most nine in lifted dimension three, and every site on one costs at most four in lifted dimension two. Write $a$ for the total on the four vertices and $R_0$ for the total on the union of the cross edges. Then their four loads sum to $R_0+a$. Write $q,r$ for the two interior sites of $E$ and their masses. At each cross edge let $M_i$ be the load at the position closer to the vertex of $E$, $L_i$ the load at the other inner position. Put $M=\sum M_i$, $L=\sum L_i$, so $R_0=a+L+M$. Let $d_A,d_B$ be the centroid loads and $P_1,\ldots,P_4$ the two interior loads of the opposite edge and the centroids of $C,D$.

Each $L_i$ occurs on the inner line through a centroid of $A$ or $B$ and one of $q,r$. Write $T_i$ for the total on that line. The line is straddled by activity, so $T_i\le18$ by the [straddling test](spatial2.md#terminal-restrictions-and-binary-levels) since the face is nonterminal. In particular
$$
 \sum T_i=2(q+r+d_A+d_B)+L.
$$
Counting all positions now gives
$$
 2(98-N)=
 \sum_{\text{cross edges }H}(9-|H|)
 +\sum_i(4-M_i)+\sum_i(18-T_i)+2\sum_i(9-P_i).
$$
Indeed the terms subtracted on the right sum to $(R_0+a)+M+2(q+r+d_A+d_B)+L+2\sum P_i=2N$. All deficits are nonnegative. If $N\ge97$, at least one centroid among $C,D$ carries nine. An inner line through that centroid has endpoints at one of the two interior positions of the opposite edge to $E$, and at one of the $M_i$. Their combined load is at least $9+4-2=11$, impossible by middle-nine.

## Four active faces with two rational faces

**Theorem.** Suppose $N>L(6)$, the full rational projection has dimension three and all four tetrahedral faces are active. In particular each projects onto a spanning subset of its triangular plane and admits a comparison positive on the whole face in that projection. Suppose $A,B$ are nonterminal and the heights on $C\cup D$ are rational in one frame after a common affine correction. This arrangement is impossible. In particular, for rational faces $C,D$ it suffices that their common edge have at least ten labels. There is no condition on $E=A\cap B$.

We have $N\ge97$ and $N-L(5)\ge49$ by the [lower bounds](triangle.md#counts-and-the-middle-section). Take the common rational frame. We may assume the primary directions coincide, by the first part of the note. The cross-edge count guarantees that one of the primary covectors, say $f_A$, is rational in this frame, by evaluating on three independent rational height images. Write $f_B=\lambda f_A$.

### Rational ratio

For rational $\lambda$ the evaluations of $f_A$ are affine modulo $\mathbb Q$ separately on all four faces. By [gluing the affine predictions](tetrahedron3.md#gluing-face-readings-even-at-absent-corners) the predictions must agree on every edge. Indeed a nonempty disagreement drawing would contain a directed cycle with the difference of predictions at each successive vertex equal up to sign to twice the preceding difference. This is impossible in $K/\mathbb Q$. Interpolating the four predictions gives a single affine correction and hence a rational row beyond the full projection.

### Irrational ratio

Now assume $\lambda\notin\mathbb Q$. Both primary covectors annihilate the images of projected relations on $E$ because their values there are rational and proportional by $\lambda$. The covector $f_B$ likewise annihilates the images on either of the other edges of $B$, where the heights and $f_A$ are rational. Each of the three edges has lifted dimension at most three, so costs at most nine, each of its sites at most four. Also $d_A,d_B\le8$ by the [centroid interval bound](tetrahedron3.md#nonterminal-faces). Thus $|B|\le27+8=35$.

We claim $A\cap R$ spans the plane of $A$. Label the vertices by their opposite faces. For either vertex $i=C,D$ of $E$ the exterior $O_i$ of the opposite face has at least 49 labels. At most nine of these labels are on $E$, at most eight at the two inner positions of the cross edge in $B$ incident to $i$, and at most $8+8+9=25$ at centroids. Thus the two inner positions on the cross edge in $A$ incident to $i$ have total at least seven. If the claimed span fails, exactly one of them occurs for each $i$ and none of the three vertices of $A$ occurs. Indeed two positions on either of the two cross edges of $A$, together with an interior position of the other edge, span the plane.

Now $O_B\le18+8+36=62$, counting those two positions, $d_A$, the two inner positions of the edge opposite $E$ and $d_C,d_D$. But $E$ then consists of at most its two inner positions, each with at most four labels. Thus $|B|\le8+9+9+8=34$. This gives $N\le96$ and proves the span claim.

Since $f_A$ and the heights on $A\cap R$ are rational, the spanning positions force the affine correction on $A$ to be rational. Hence $f_Au$ is rational everywhere on $A$, and so on the entire boundary of $B$. Consequently $f_B$ annihilates the height images of every projected relation on this boundary, by irrationality of $\lambda$. Subtract the resulting rational affine prediction of $s_B$ on that boundary to make it zero there.

Only one centroid endpoint of $B$ can have exterior contact. A representation involving other sites has reading zero after removal of the centroid labels, and an extreme representation retains the same reading upon that removal. If this endpoint support is retained it contains the entire boundary by activity of $B$. The other centroid groups can be filled privately by squares in the two residual coordinates after specialization. Thus the at most two endpoint planes of $A$ and this one plane through the same primary line suffice. If there is no retained endpoint with exterior contact, $E$ itself needs at most one mark. With three or more occupied positions the primary is affine there and the projected edge is active, hence terminal. With fewer positions only single-site tests occur. Each such group is covered by an endpoint support if a private label of the group is used, since the primary is constant on the group. Otherwise it is on $R$ or can be replaced by a private square.

In every case select the primary line and the at most three planes through it. They admit rational coordinates by normalizing up to three directions in the quotient. [Simultaneous specialization](triangle.md#rational-specialization-and-supports) retains both primary readings and the terminal sets. The private replacements preserve each primary value by changing only the two complementary coordinates. The resulting rational hollow lift contradicts $N>L(6)$. $\square$

## Two rational faces leave only an isolated face at 97 through 101

In the same all-active setting suppose only that $C,D$ are rational individually. If $N>L(6)$ then
$$
97\le N\le101.
$$
Furthermore $f_A,f_B$ are proportional with **rational** ratio, and after interchanging $C,D$ if needed, every edge of $C$ has height rank at most two on projected relations. Each of its edges therefore costs at most nine and each boundary site at most four.

Indeed distinct directions and a common rational frame for the union were already treated. In particular the edge $C\cap D$ costs at most nine. For each rational face separately work in a height basis in which the height images of projected relations are rational. A cross edge with height rank three makes the corresponding primary covector rational in this basis by evaluation.

If the proportionality ratio is irrational, at least one of the two cross edges in $C$ must have height rank at most two, and likewise for $D$. Also $E$ costs at most nine as above. Partition the other twelve positions by using one inner triple per face. Use the line in $A$ where the numerator indexed by $B$ is one, and the line in $B$ where the numerator indexed by $A$ is one. Each costs eighteen at most. Similarly use the line in $C$ with numerator $D$ equal to one and the line in $D$ with numerator $C$ equal to one. Each has one end of mass at most four from the cross edge of small height rank. Each therefore costs at most $4+8+9=21$, or at most nineteen if the middle carries nine. Thus
$$
           N\le 2\cdot9+2\cdot18+2\cdot21=96.
$$

The ratio is therefore rational. Scale the primary readings to have the same height covector $f$. By the cross-edge count this covector reads rationally after affine correction on at least one rational face, say $D$. If the same held on $C$, the cycle argument would give an extra global rational reading. Thus neither cross edge of $C$ nor $C\cap D$ can have height rank three. This proves the isolation assertion.

For the count label each vertex by its opposite face. Write $b_{ij}$ for the mass at $2e_i+e_j$ and $T_{ij}$ for the mass of the line $p_j=1$ in face $i$. Also use face letters for their masses. Put $m=\lfloor(N-1)/2\rfloor$. We have
$$
   A,B\le M=\max(48,(N-1)/4+22).
$$
Indeed an active nonterminal face has affine dimension five and full rational projection dimension three. For a binary reading use the [layer bound of 24](tetrahedron3.md#a-layer-on-the-triangular-grid-costs-at-most-24). Without one use the [local bound](spatial2.md#a-local-bound-in-affine-dimension-five) and $L(4)\le(N-1)/4$.

When $d_D\le8$ use the identity
$$
\begin{aligned}
 2N={}&D+A+T_{AD}+T_{BC}+T_{BA}+|C\cap B|\\
      &+b_{BA}+b_{AB}+b_{AD}+b_{DB}+2d_C+d_D\\
 \le{}& m+M+54+9+16+18+8=m+M+105.
\end{aligned}
$$
When $d_D=9$, middle-nine bounds $T_{DC}$ by nineteen. Use
$$
\begin{aligned}
 2N={}&A+B+T_{AB}+T_{BA}+T_{DC}+|C\cap D|\\
      &+b_{BA}+b_{AB}+b_{BD}+b_{AD}+2d_C+d_D\\
 \le{}&2M+36+19+9+16+18+9=2M+107 .
\end{aligned}
$$
In both identities each of the twenty positions occurs exactly twice, and the four separate $b$ terms lie on $C$. At $N=102$ both bounds give $204\le203$. For larger $N$ the right sides increase by at most $5/4$ per step, proving the claim. $\square$
