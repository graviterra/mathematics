# Moving one entry in the four-support obstruction

[Deletion bound and hypotheses](exchange.md#paying-for-the-exceptional-equations-with-at-most-three-labels) · [Triple intersections](quotient.md#triple-intersections-in-a-four-dimensional-base) · [Bilinear elimination](pairing.md) · [A rational replacement with eleven unchanged entries](switch.md)

Use the four maximal mixed supports $J_i$ of the deletion theorem, in projection dimension four, with distinct primary directions and its hypothesis (4) on child kernels. Write $P$ for projected columns including constants, $Y$ for the two heights, $\ell_i$ for the primary covectors and $r_i$ for their rational rows after projected adjustments. Write $D_S=\ker_{\mathbb Q}(P|_S)$, $T_i=\bigcap_{j\ne i}J_j$, $R=\bigcup T_i$, $B=\bigcap J_i$, $U_i=Y(D_{T_i})$, $W=Y(D_R)$. The images here are rational vector spaces inside $K^2$. Repeated sites are allowed.

## When one deletion does not suffice by the rank test

Suppose the prescribed system fails rationally. If any deletion cost $\delta_i$ of the cited theorem is at most one, that theorem already suffices with a loss of at most one label. Otherwise the following conclusions hold.

1. At least three column spans of $T_i$ projectivize to lines through one projective point, possibly at infinity. The fourth is such a line or a single projective point outside the others. The common set $B$ has at most one label.
2. The cross-ratio is quadratic, $\dim_{\mathbb Q}W=4$, and $3\le |T_i\setminus B|\le |T_i|\le4$ for each $i$. Thus if $B$ is occupied the deletion cost is at most two.
3. If all four projected spans are lines, either the four $U_i$ are independent rational lines or all four are the **same** rational line. In the latter case $B$ is empty. If one projection is a point, its $U_i$ has rank two and the other three give the same rational line. Again $B$ is empty.

**Proof.** The [common field argument with mandatory kernels](quotient.md#allowing-mandatory-child-kernels) gives $\dim_{\mathbb Q}W\ge2[\mathbb Q(t):\mathbb Q]\ge4$ for cross-ratio $t$, and each $\ell_i W$ has rational dimension at least two. Every $T_i\setminus B$ has at least three labels since it raises the projected rank by at least one and the nullity by at least two.

Put $W_i=\operatorname{col}_{\mathbb Q}P_{T_i}$ and $L=\bigcap_i\operatorname{col}_{\mathbb Q}P_{J_i}$. By the [flat argument](quotient.md#triple-intersections-in-a-four-dimensional-base), $\dim W_i\le2$. The images of $W_i$ modulo $L$ are nonzero and form a direct sum. Indeed in a sum in $L$ each summand belongs to the missing support span by subtraction. Therefore $\dim L\le1$. If $W_i$ has dimension one its three outside labels at one site span both height directions. At most one $U_i$ has height rank two since two such triples would rationalize all four covectors in the frame of their shared two. Hence at least three $W_i$ have dimension two, giving $L\ne0$ and $L\subseteq W_i$ for each such space.

Choose $0\ne p\in L$. For each $W_i$ containing $p$ fix a representative $Pa_i=p$ on $T_i$ and put $x_i=Ya_i$. Just as in the [distinct-site calculation](quotient.md#distinct-projected-sites-with-or-without-a-common-label),
$$
 W=\sum U_i+\langle x_i-x_j:\ p\in W_i\cap W_j\rangle_{\mathbb Q}.
$$
A triple whose span misses $p$ contributes only $U_i$, by the direct sum modulo $L$. If one triple has height rank two, use its three incident covectors in the rational frame of any two of them. Each $U_j$ is rational in this frame by the two common covectors. If the rank-two triple contains $p$ in its span, differences from its $x_i$ are rational as well. Otherwise the remaining three $U_j$ each have rank one and the missing triple is a single site. In that case $\ell_i$ for its missing index reads all three other triples and all their $x_j-x_k$ rationally. We treat that possibility below.


In the former case all of $W$ would be rational in a two-dimensional frame, impossible. In the latter, the vectors in that rational frame read rationally by $\ell_i$ form at most a rational line, since otherwise the fourth covector too would be rational. Every other $U_j$ is nonzero because three labels cannot lift to a line. They therefore coincide. Only two independent differences of the remaining three $x_j$ can be added to $U_i$, so $\dim_{\mathbb Q}W\le4$. The exceptional single site is outside the other three projective lines by the direct sum. There is no common label in this case.

Otherwise all $W_i$ have dimension two. Each $U_i$ is a nonzero rational line by evaluation with two incident covectors. Two distinct lines $U_i,U_j$ already span the rational inverse image of $\mathbb Q^2$ under the two covectors common to the two triples. Thus $x_i-x_j\in U_i+U_j$ whenever the lines differ. If at least two lines differ, the graph joining unequal lines is connected and $W=\sum U_i$. Dimension at least four forces independence. If all coincide, the three differences add at most three dimensions, giving at most four in total. A common label would allow all $x_i$ equal, impossible in this last case. In the independent case $Y(D_B)=0$, so there can be at most one label over the common point.

In all cases the field bound forces dimension four and degree two. The projected lines have lifted dimension two and the exceptional single site has lifted dimension two as well. The cap four gives the cardinality assertions. With a common label at most three columns are outside $J_i$ in $R$, and at least one raises rank. This completes the proof. $\square$

## Reduction to twelve scalar entries

In the independent case choose rational generators $u_j$ of $U_j$, meaning generators over $\mathbb Q$ of these subspaces in $K^2$. Any two are independent over $K$ by the two common reading test. Now
$$
 Y(D_{R\cap J_i})=\bigoplus_{j\ne i}\mathbb Q u_j. \tag{1}
$$
Indeed the right side is included and $\ell_i$ reads it rationally. The remaining basis vector cannot be read rationally since $\dim_{\mathbb Q}\ell_i W\ge2$.

Put $c_{ij}=\ell_i u_j\in\mathbb Q$ for $i\ne j$. On the triple labels any replacement given by a rational linear map on $W$ sending $u_j$ to $u_j'$ recovers the primary rows on their projected relations if
$$
 \ell_i' u_j'=c_{ij}\qquad(i\ne j). \tag{2}
$$
This is precisely the off-diagonal matrix pattern of the [twelve-label example](rigid.md), with arbitrary entries. It is also sufficient for linear extension to all the other labels, subject to open tests as follows.

Choose the new heights on $R$ inducing that map on $Y(D_R)$ by fixing representatives of a basis of the projected columns and taking their rational relations. For each $J_i$ find a projected correction to the prescribed primary reading using (1). Its coefficients solve a fixed rational linear system with variable right hand side. Each label outside $R$ on two sets can now be given its two heights by solving the two independent reading equations. On private labels choose one complementary height freely. Require the two heights to kill each $Z_i$ of the [deletion theorem](exchange.md#paying-for-the-exceptional-equations-with-at-most-three-labels). The primary equation already does this. The complementary height can be extended on private entries since $Z_i\cap\mathbb Q^M$ lies on $R$ by hypothesis (4), and the original heights killed it there. Require the usual surviving nonzero tests after this extension.

In particular a rational parametrization of (2) through the original witness suffices for descent. All steps use fixed rational pivots or keep the appropriate determinants nonzero. The parameters can recover the original witness, so the required open tests hold simultaneously on a nonempty open subset of parameter space.


## Changing one entry and keeping all old surviving supports safe

Choose any $i\ne j$. There is a rational row $s$ on $J_i$ whose restriction to $D_{R\cap J_i}$ reads the $u_j$ coordinate of $Y$ in (1), with $sZ_i=0$. Indeed the specified functional and zero agree on the intersection since $Y$ kills $Z_i$. Extend from the sum by linear algebra. Fix any such extension.

**Proposition.** The system with the single replacement
$$
 r_i'=r_i+(\gamma-c_{ij})s
$$
admits a rational parametrization through the original witness when $\gamma$ is allowed to vary. This construction preserves the entire lifted row space on every old surviving support, after extension of scalars. It gives infinitely many rational $\gamma$ if the original prescribed system fails rationally.

**Proof.** Leave the entry $(i,j)$ out of (2). Represent the remaining eleven equations by a bipartite graph, with covectors on one side and generators on the other. Repeatedly remove a vertex of degree at most two. This eliminates the whole graph. Indeed a nonempty remaining graph of minimum degree three would contain all neighbors of each of its vertices in the original connected cubic graph with twelve edges, which would force the missing edge back in.

Insert the vertices in reverse order. Each insertion requires solving at most two scalar linear equations for two coordinates. The two neighbors in a double equation are independent at the original witness, on either side. In a single equation use one nonzero pivot and one free coordinate. In degree zero both coordinates are free. Retain the finitely many nonzero pivots, and keep all original pairwise independence tests. The resulting rational functions contain the original solution. Set $\gamma=\ell_i'u_j'$ from that solution family. By the choice of $s$ this gives the new prescribed row on the relations in (1). The extension to other labels above works unchanged because $sZ_i=0$.

For every old surviving $I$ in $J_k$ put $D_I^*=\ker_{\mathbb Q}((P,r_k)|_I)$. On this support the lifted row space is rational by the [last gain](patches.md#only-the-remaining-comparisons-impose-equations). Its full kernel is therefore spanned over $K$ by its rational relations, exactly $D_I^*\cap\ker Y$ over $\mathbb Q$. The new heights kill these by the $Z_k$ equations. Keep one minor witnessing the original lifted rank on each $I$. The kernels, hence the row spaces, are now equal on every such $I$. This protects all subsets of those supports as well, including when $k=i$.

All the nonvanishings hold together at the given witness. If $\gamma$ were constant it would equal $c_{ij}$ and rational specialization would solve the original prescribed system. Otherwise its values on rational parameters avoiding the exceptional zero sets are infinite, since any finite list of values can be avoided by another polynomial nonvanishing. $\square$

**Remaining test.** At a rational specialization all other lists retain their primary readings. On $J_i$ one need only test supports active on $(P,r_i')$ that are contained in no old surviving support. If there are none, descent follows. Otherwise one must still exclude comparisons there using the new heights. This is a genuine condition. Rationality of the eleven pairings, even with all old surviving row spaces retained, gives no general exclusion for those supports.


## The other two types of triple intersections

Put $V_i=Y(D_{R\cap J_i})$. In each case $\dim_{\mathbb Q}V_i=3$. We give the three generators below. They are independent by $\dim_{\mathbb Q}W=4$, and $\dim_{\mathbb Q}\ell_i W\ge2$ precludes a fourth. Thus specifying $\ell_i$ on these generators suffices, with the same linear extension and old kernel argument. In both cases one entry can again be freed while retaining the other eleven.

### Four equal lines

Write $U_i=\mathbb Q u$ for all $i$. Take $x_4=0$ by subtracting a common vector, which does not change any differences. The generators of $V_i$ are $u$ and two independent differences among the three $x_j$ with $j\ne i$. For any distinct $j,k$, the vectors $u,x_j-x_k$ are independent over $K$. Indeed two common covectors read them rationally and they are independent over $\mathbb Q$.

If any covector kills $u$, number it fourth. Divide each covector nonzero on $u$ and its row by its rational value there. Choose coordinates with $u=(0,1)$, so the first three covectors are $(t_i,1)$. Write $x_j=(X_j,Y_j)$ and
$$
 a_{ij}=\ell_i x_j\quad(1\le i,j\le3,\ i\ne j),\qquad
 b_j=\ell_4(x_j-x_3)\quad(1\le j\le3).
$$
All these entries are rational and $b_3=0$. Drop $a_{31}$. Put $d=\ell_4 x_3$, a free parameter. There are two coordinate choices.

* If $\ell_4u=0$, use $\ell_4,\ell_1$ as coordinate rows. Thus $X_j=b_j+d$ for $j\le3$ and $Y_2=a_{12},Y_3=a_{13}$.
* Otherwise use $\ell_1-\ell_4,\ell_4$ as coordinate rows. Thus $Y_j=b_j+d$ for $j\le3$ and $X_2=a_{12}-Y_2,X_3=a_{13}-Y_3$.

In both cases put
$$
 t_2=(a_{23}-Y_3)/X_3,\qquad t_3=(a_{32}-Y_2)/X_2.
$$
Determine the remaining coordinate of $x_1$ from $t_2 X_1+Y_1=a_{21}$. In the second case $t_2\ne0$ by distinctness. The first two denominators are nonzero at the original solution by independence from $u$. Set $\gamma=t_3X_1+Y_1$. On $V_3$ replace the reading of $x_1$ by $\gamma$, leaving the readings of $u,x_2$ fixed. As above this is implemented on $J_3$ by a rational row $s$ killing $Z_3$. In either case the changed coordinate is the only one freed.

### One triple at a single site

Number the exceptional triple fourth. Choose a rational basis $u,v$ of $U_4$, with $u$ generating the common line of the other triples. Indeed those lines are rational in the height frame of $U_4$, hence contained in it. Use $u,v$ as the height basis and translate $x_1,x_2,x_3$ so $x_3=0$. Then
$$
 V_1=\langle u,v,x_2\rangle,\quad V_2=\langle u,v,x_1\rangle,\quad
 V_3=\langle u,v,x_1-x_2\rangle,\quad V_4=\langle u,x_1,x_2\rangle
$$
over $\mathbb Q$. The first three covectors are rational and fixed by their values on $u,v$. Fix $\ell_4u$ and let $\ell_4 v$ vary. Solve for $x_1$ by its fixed readings under $\ell_2,\ell_4$ and for $x_2$ by its readings under $\ell_1,\ell_4$. All inverses exist at the witness. Put $\gamma=\ell_3(x_1-x_2)$, freeing this entry alone on $V_3$. Again the linear extension works and the two unchanged generators in $V_3$ span the height plane.

The coordinate choices can be undone by a common height basis change when reconstructing the original witness. Nonconstant variation of $\gamma$ in each case follows by the earlier specialization argument. These constructions act on the images of rational relations. They never require a common projected point $p$ to be an occupied site.


## Only finitely many parameter values can work

The preceding rational parametrizations open up the pairing equations. There is a sharp restriction when we also require hollowness, **even allowing the second height to exclude comparisons that the new primary reading admits**.

**Theorem.** In each displayed one-entry construction, up to a common height basis change there is a single rational parameter for the pairings. Keep the nonzero determinants of the construction and the old surviving ranks. There is a computable finite list of rational parameter values outside of which no hollow specialization is possible. For each value on the list the remaining test reduces to finitely many linear systems with nonvanishing conditions. This statement concerns the indicated families factoring through $W$ and preserving the $Z_i$.

### One parameter

For the independent case renumber to free $(1,2)$. Use $\ell_3,\ell_4$ as coordinate rows, suppressing primes on new vectors. Then
$$
 u_1=(c_{31},c_{41}),\quad u_2=(c_{32},c_{42}),\quad
 \ell_2=(a,b),\qquad a c_{31}+b c_{41}=c_{21}.
$$
This affine line is the parameter space. Take
$$
 u_3=((c_{23}-b c_{43})/a,c_{43}),\qquad
 u_4=(c_{34},(c_{24}-a c_{34})/b).
$$
Solve for $\ell_1$ using $u_3,u_4$. All divisions are allowed by pairwise independence. This describes every solution with these independences. For the other two types the parameters $d$ and $\ell_4v$ were already explicit.

### A small integral reading on three relations

On the changed $J_i$ choose three integral projected relations $d_1,d_2,d_3$ supported on $R\cap J_i$ whose original images are nonzero integer multiples of the displayed generators of $V_i$. This is possible by clearing denominators. Order them with the changed entry last. The first two images remain independent over $K$ in the constructions. Write $A$ for the two by three matrix of the three new height images.

Fix a strictly positive rational probability vector $x$ and signed integral vector $z$ of sum one witnessing projected activity on $J_i$. Choose a rational $\varepsilon>0$ small enough that $x\pm\varepsilon d_j$ are strictly positive for $1\le j\le3$.

At a rational hollow lift the row space of $A$ must contain some
$$
 0\ne w\in\mathbb Z^3,\qquad |w_j|\le 4/\varepsilon. \tag{3}
$$
To see this, use the pair of columns of $A$ of largest absolute determinant as the two coordinate axes. Every column now has length at most $\sqrt2$ by Cramer's rule. Their integral span $\Lambda$ is a lattice since the columns are rational and span the plane. The positive means over the fixed projected mean contain a disk of radius $\varepsilon/2$ about the new height mean of $x$, by the four perturbations using the chosen pair. This disk misses the translate of $\Lambda$ by the height mean of $z$, since all its lattice points would be signed representations. Thus the covering radius of $\Lambda$ is at least $\varepsilon/2$.

Choose a shortest nonzero lattice vector $v_0$. It is primitive, so extend to a basis $v_0,w_0$ and reduce $w_0$ modulo $v_0$ to have parallel component of length at most $|v_0|/2$. The covering radius is at most $(|v_0|+|w_0|)/2\le |w_0|$ by rounding basis coordinates. The linear form zero on $v_0$ and one on $w_0$ has norm at most $2/(\sqrt3 |w_0|)$ by the perpendicular component bound. Evaluating this integral lattice form on the three columns gives (3).

### Finite root test and completion

For each $w$ in (3) impose
$$
 \det\begin{pmatrix}A\\w\end{pmatrix}=0.
$$
At the original algebraic witness the only rational rows in the span of $A$ are proportional to the original primary evaluations on $d_1,d_2,d_3$. Indeed two independent rational rows would give a nonzero rational relation on the three columns, contradicting their independence over $\mathbb Q$. The primary evaluations are nonzero as a tuple, since the first two columns span the height plane. For $w$ proportional to that tuple, inclusion at a changed value of $\gamma$ would put $(0,0,1)$ in the row space by subtraction, impossible by the same two-column independence. The original value of $\gamma$ cannot solve the rational problem under the failure hypothesis.

For every other $w$ the determinant is nonzero at the original witness, hence gives a nonzero univariate polynomial upon clearing denominators. **Each $w$ supplies at most two candidates in every case.** Column scalings from the chosen integral relations do not affect the degree bounds.

* In the independent case multiply the determinant by $ab$ in the displayed formulas. Only one column has a denominator $a$ and only one has a denominator $b$, both with affine numerators.
* With four equal lines use columns $u,x_2,x_1$ in coordinates $(X,\ell_1)$. The first column is constant and the second affine. If $\ell_4u=0$, then $X_1$ is affine and $\ell_1 x_1=a_{21}-(a_{23}-a_{13})X_1/X_3$. In the other case
$$
 X_1=\frac{(a_{21}-Y_1)X_3}{a_{23}-d},\qquad
 \ell_1x_1=a_{21}+\frac{(a_{13}-a_{23})(a_{21}-Y_1)}{a_{23}-d}.
$$
  In both cases, on clearing the one affine denominator, the last column has degrees at most two and one in its respective coordinates. The second column has constant second coordinate $a_{12}$. Every minor therefore has degree at most two after clearing.
* With one triple at a single site the columns are $u,v,x_1-x_2$. The first two are fixed and the last is the difference of two vectors given by ratios of affine polynomials, each vector having one common denominator.

Take the rational roots and retain only parameters where the formulas are defined and the required determinants are nonzero. In particular, almost all rational values on the parametrizations fail the hollow test.

At each candidate the primary covectors and readings are fixed. The extension equations, including the $Z_k$ conditions, are linear. For every support $I$ still active on $(P,r_i')$ choose witnesses $x_I,z_I$ as above for this augmented projection and an integral basis $e_1,\ldots,e_m$ of its integer relation lattice. Choose $\varepsilon_I>0$ keeping $x_I\pm\varepsilon_I e_j$ positive. One complementary rational height $y$ remains. Its values on the $e_j$ cannot all vanish, since then $I$ fails the test. Divide the tuple by the positive generator of the subgroup generated by these rational values. Each resulting integer has absolute value at most $1/(2\varepsilon_I)$. Otherwise positive readings would cover an interval of length greater than one in this normalization, meeting the translate of $\mathbb Z$ attained by signed representations.

Enumerate the resulting finite list of primitive tuples, extending each to a rational row on $I$ by linear algebra. Keep only rows excluding a comparison on all of $I$, using the [finite activity test](quotient.md#how-to-let-the-local-rows-change). Requiring the complementary height to induce such a tuple up to a nonzero scalar gives linear equations and a nonvanishing. Test the choices for all these supports simultaneously, including the old open conditions, by rational elimination and polynomial nonvanishing. This is exact because a row with proportional evaluations differs from the specified multiple only by a row of the augmented projection. The unchanged lists are already protected by construction. $\square$

No argument here forces any one of these finite lists to succeed. A replacement changing more readings or allowing different height relations on $R$ can go beyond this test.
