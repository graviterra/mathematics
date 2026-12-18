# Changing the readings with two free coordinates

[Stabilization problem](README.md) · [Four subspaces](four.md) · [Common field calculation](pencil.md) · [Twelve labels](rigid.md)

**Main result.** Fix any finite rational projection $P$ including the constant row, in any dimension. If it has at most four inclusion-maximal active supports, it is decidable whether appending two rational coordinates makes the array hollow. Success produces actual rational coordinates. The local readings can all change, including on the shared labels. The test allows arbitrarily many smaller active supports.

Only the number of maximal supports matters for this result. With more than four, the method still decides each proposed assignment to at most four output directions. It does not prove the existence of a successful assignment. The finite lists used below can be very large.

First we give a way to work around an irrational cross-ratio in a **fixed** system. We then let the local readings vary.

## What three distinct output directions force

Use the [notation of the four-direction calculation](pencil.md#four-directions-with-complete-freedom-to-move-the-lines) over $E=\mathbb Q$, $K=\overline{\mathbb Q}$. In $T\subset K^2$ suppose the four rational subspaces are
$$
H_i=D_i v_i,\qquad
v_i=(1,0), (0,1), (1,1), (1,t)
$$
in that order, with $t\notin\mathbb Q$. Put $F=\mathbb Q(t)$ and
$$
A=\{a\in K:aF\subseteq\bigcap_i D_i\}.
$$
This is the largest $F$-vector space in the intersection. It is computed by intersecting the inverse images of $\bigcap_i D_i$ under multiplication by $1,t,\ldots,t^{[F:\mathbb Q]-1}$. Set $S=A\times A\subseteq T$.

Suppose $f:T\to\mathbb Q^2$ is rational linear with $f(H_i)\subseteq L_i$, for assigned rational lines $L_i$. If at least three assigned lines are distinct, then
$$
f(S)=0. \tag{1}
$$
In particular (1) applies if at least three distinct nonzero image lines occur. It can apply even if a subspace maps to zero, since such a subspace can be assigned any line.

**Proof.** Put three distinctly assigned indices first. A change of coordinates over $F$ sends their original directions to the axes and diagonal. It preserves $S$ and sends the fourth direction to $(1,t')$ with $F=\mathbb Q(t')$, by the cross-ratio transformation rule. All four new subspaces still contain $A$ times their normalized representatives since $A$ is an $F$-space. Normalize the first three assigned lines over $\mathbb Q$ in the same order. On $S$ the axes force $f(x,y)=(\varphi(x),\psi(y))$ and the diagonal forces $\varphi=\psi$. If the fourth assigned line is vertical then $\varphi=0$. Otherwise its rational slope $r$ forces $\varphi((t'-r)x)=0$ for every $x\in A$. Since $t'-r$ is an invertible element of $F$, this again gives $\varphi=0$. $\square$

This is stronger than a rank-one bound on $S$ when at least three lines must survive. Without that hypothesis any nonzero rational linear functional on $T$ with a nonzero value on $S$, followed by inclusion into one target line, disproves (1) when $S\ne0$.

## A sufficient test after removing the common field

For three or four assigned lines, passing to $T/S$ is lossless by (1). This alone does not ensure that the required lower ranks survive. Here is a sufficient test for keeping them, or any finite list of open conditions expressed as nonzero polynomials in $f$.

Take the finite-dimensional $F$-span $B\subseteq K$ of all coordinate entries of $T$. Choose a complement $C$ with $B=A\oplus C$. Let $\rho:B\to C$ be projection along $A$. If all open conditions hold at the map $f_0=(\rho,\rho)|_T$ into $K^2$, then there is a rational map satisfying them and $\dim f(H_i)\le1$ for all four $i$.

Indeed $f_0(T)$ identifies with $T/S$, and $f_0(H_i)=\rho(D_i)v_i$. Because $A\subset D_i$, one has $\rho(D_i)=D_i\cap C$. No nonzero $F$-space is in the intersection of these four images of the $D_i$. Apply the [four-direction result](pencil.md) to $f_0(T)$ with the open conditions pulled back by composition with $f_0$. If fewer than four nonzero groups survive, the three-line result suffices. One may also embed $C$ into $K$ by any injective $F$-linear map before testing the conditions. Each such map preserves the absence of a common $F$-space.

For an exact decision with assigned directions one instead uses the linear systems below on $T/S$, or on $T$ itself. For one or two assigned directions one must allow the full $T$. A vanishing determinant at a particular choice of $\rho$ does not establish impossibility.

## How to let the local rows change

Write $P$ as a matrix of rational rows evaluated on $N$ labels. A set $J$ of at least two labels is active if there are a strictly positive probability vector and a signed integer vector of sum one on $J$ having identical $P$-values. This is decidable. Clear denominators, enumerate all integral means in the coordinate box, test integer solvability by Smith normal form and strict positive feasibility by rational linear programming. An inactive support remains inactive on adding rows.

On each active support $I$ choose a matrix $R_I$ from the computable finite list in [Kryeziu, Lemma 2.3 and Theorem 2.4](https://arxiv.org/pdf/2612.26343#page=5). We use precisely the following consequence. An array over the rationals passes the hollow test if and only if, for some choices, each row of $R_I$ is in its affine evaluation space on $I$. Indeed the list covers every avoiding closed subgroup, and each listed matrix is itself sufficient on its support. Inactive supports require no test. None of the choices on an active $I$ can lie entirely in the row span of $P|_I$, since then the projected comparison would violate the test for $R_I$. Enumerate all choices. For a problem about prescribed rows alone, simply use those rows, provided each maximal active support is assigned at least one extra independent row.

Let $D=\ker_{\mathbb Q}P$ and $D_I=D\cap\mathbb Q^I$ using zero extension. Two new rows act on $D$ by a map $f:D\to\mathbb Q^2$. Every such map extends to the entire label space. A requested row $a$ on $I$ is realized precisely when its restriction to $D_I$ belongs to the row span of $f|_{D_I}$. Indeed a row vanishing on $D_I$ is already in the row span of $P|_I$.

### One direction per maximal support

On each maximal active support $J$ choose one row $b_J$ of $R_J$ nonzero on $D_J$. Realizing it is equivalent to the existence of a rational target line $L_J$ such that

$$
f(D_J\cap\ker b_J)\subseteq L_J,\qquad f(D_J)\not\subseteq L_J. \tag{2}
$$

For a nonzero functional annihilating $L_J$, its composite with $f|_{D_J}$ must be a nonzero scalar multiple of $b_J|_{D_J}$, which proves both directions. This remains valid if the image of the first subspace is zero.

For each active $I$ choose one maximal $J\supseteq I$, allowing $J=I$. On $D_I$ let $W_I$ be the span of the rows of $R_I$ together with $b_J|_I$, and set $U_I$ equal to their common kernel in $D_I$. The extra row is legitimate since it is already required on $J$. Let $g=\dim W_I$ and $\delta=\dim\langle b_J|_{D_I}\rangle$, either zero or one. Besides (2) the following list gives necessary and sufficient tests.

| Situation | Further requirements |
|---|---|
| $g>1+\delta$ | Reject this choice |
| $g=\delta$ | None |
| $g=1+\delta$ | $f(U_I)=0$ and $\operatorname{rank}(f\vert_{D_I})=g$ |

To prove the table, (2) gives an annihilating functional of $L_J$ whose composite on $D_I$ spans the inherited row. Thus $f|_{D_I}$ has rank at most $1+\delta$ and already delivers that inherited row. If the remaining requests fill the bound, the row space must equal $W_I$, which is exactly the last test. Every requested row on $I$ is accounted for even when $I$ belongs to several maximal supports. Imposing the other maximal tests separately already guarantees their restrictions.

The last line of the table contributes only homogeneous rational linear equations and open rank conditions. It introduces **no new directions**. In particular the common quotient by $\sum U_I$ over those cases is mandatory for this branch. No assumption that every relation of a starting algebraic lift survives is needed.

### Deciding the remaining pencil

Enumerate partitions of the maximal supports into classes having identical assigned lines, with at most four classes. A single invertible rational change in the two new rows normalizes up to three distinct lines to the axes and diagonal. With a fourth, take its representative to be $(1,r)$ for $r\in\mathbb Q\setminus\{0,1\}$. For the hollow problem all tests are invariant under this basis change. For arbitrary additional polynomial nonvanishings on the map, include a final variable invertible rational matrix in those tests to undo the normalization.

The containments in (2) and the vanishing requirements of the table form a linear system in the entries of $f$. Its coefficients are affine linear in $r$. The remaining tests are polynomial nonvanishings, allowing a finite disjunction for the choice of a nonzero minor or vector entry in each test.

* With at most three lines, parametrize the rational solution space by elimination and test if the product of the open conditions vanishes identically there.
* With four lines, first work over $\mathbb Q(r)$. Choose a nonzero maximal pivot determinant $\Delta(r)$, taking $\Delta=1$ in rank zero. Parametrize by elimination on $\Delta(r)\ne0$. Clear denominators in the product of the open conditions and test the resulting polynomial for being nonzero. A nonzero polynomial gives a rational specialization avoiding $r(r-1)\Delta(r)=0$ as well, since $\mathbb Q$ is infinite. All omitted rational roots of $\Delta$ are computable individually by the rational root theorem. Test each admissible one by ordinary rational elimination again.

For the normalized four groups of (1), the fixed-direction linear system for four distinct output lines has constant rank for all rational $r$ even before quotienting. In the [scalar calculation](pencil.md), the last columns modulo the first three groups are injective under $\omega$ by multiplication by $t-r$. The pivot enumeration also works without this special property.

This finishes the decision procedure for at most four maximal active supports. For a larger family the enumeration is exact for solutions admitting the stated bound of four on the number of assigned lines of the chosen maximal rows. A different projection, or more assigned lines, may admit further solutions.

## A smaller obstruction when no child kernel is needed

In a branch with four distinct assigned directions, suppose no nontrivial equation $f(U_I)=0$ arises in the table. Let $H_i$ be the sum of $D_J\cap\ker b_J$ over the maximal supports of group $i$. Let $R$ be the set of labels appearing in supports from at least three distinct groups. Suppose this branch has an algebraic solution $Y$ with four distinct lines of normalized slopes $0,\infty,1,t$, but no rational solution. Then

$$
|R|-\operatorname{rank}P|_R=\dim D_R
\ \ge\ \dim_{\mathbb Q}Y(D_R)
\ \ge\ 2[\mathbb Q(t):\mathbb Q]\ \ge\ 4. \tag{3}
$$

Indeed set $Z=\ker_{\mathbb Q}(Y|_{D_R})$ and write $\pi:D\to D/Z$. Requiring the new map to factor through $\pi$ keeps the algebraic solution and cannot create a rational one. A rational $t$ would allow rational linear specialization. A nonrational $t$ must be a point of rank loss for the [matrix of four subspaces](four.md#theorem) on $D/Z$ with the subspaces $\pi H_i$. Otherwise the open conditions, pulled back by composition with $\pi$, specialize using a pivot valid at $t$.

Lift a kernel vector of that matrix to $h_i\in H_i$ after scalar extension. Both components of $\sum_i h_i\otimes v_i$ belong to the scalar extension of $Z$, so they vanish at any label outside $R$. There at most two independent directions contribute, forcing **each** corresponding coefficient to vanish. This holds both generically and at $t$. Thus the same kernel jump occurs on replacing each $\pi H_i$ by $\pi(H_i\cap D_R)$ and the ambient source by $D_R/Z$. The degree argument of [Step 3](four.md#step-3-restrict-to-any-cut) gives (3).

In fact $D_R/Z$ identifies rationally with $Y(D_R)$ and the restricted subspaces become $Y(H_i\cap D_R)\subseteq K v_i$. By the [four-direction rank-loss calculation](pencil.md#four-directions-with-complete-freedom-to-move-the-lines), in normalized coordinates each of these subspaces contains $\alpha\mathbb Q(t)v_i$ for the same nonzero $\alpha$. Thus the field obstruction must already occur among relations supported on $R$.

### Allowing mandatory child kernels

Let $F_i$ be the sum of all required $U_I$ assigned in the table to a maximal support in group $i$. Then $F_i\subseteq H_i$, since $U_I$ annihilates the inherited row. One may first omit any forced vectors already in $\sum_{i<j}(H_i\cap H_j)$, since a map taking the four groups to distinct lines automatically kills these vectors.

Let $M$ be the set of labels appearing in at least two groups and put
$$
C=R\ \cup\ \bigcup_i\operatorname{supp}(F_i\cap D_M),
$$
where the support of a subspace is the union of supports of its elements. Both (3) and the common field conclusion hold with $R$ replaced by $C$. Thus a child kernel makes no difference to this bound if all its group's forced relations supported on $M$ are already supported on $R$.

To prove this, take $Z=\sum_i F_i+\ker_{\mathbb Q}(Y|_{D_C})$. As above a rank drop is necessary on $D/Z$. A kernel vector of the pencil lifts to $h_i\in H_i$ such that
$$
\sum_i\big(h_i\otimes v_i+u_i\otimes v_{i+1}\big)
$$
is supported on $C$, with $u_i\in F_i$ and indices cyclic. Indeed for each $i$ the pair $(v_i,v_{i+1})$ is a basis, so the two components of a correction in $F_i$ can be expressed in that basis. The part along $v_i$ is absorbed into $h_i$ without changing its quotient class. At any label outside $M$ only one group can occur and $C\subseteq M$. Independence of this pair forces both coefficients to vanish. It follows that $u_i\in F_i\cap D_M$ after scalar extension, so all $u_i$ are supported on $C$. At every label outside $C$ we are left with at most two terms $h_i\otimes v_i$ in distinct directions. Hence all $h_i$ are also supported on $C$. The kernel comparison now works on $\pi D_C$, which identifies with $Y(D_C)$ because $Z\cap D_C=\ker_{\mathbb Q}(Y|_{D_C})$. This proves the assertion.

These tests address a projection with two further coordinates. To conclude stabilization one still needs an existence argument for every relevant size, allowing the projection to change if necessary.

## Triple intersections in a four-dimensional base

Suppose an admissible algebraic array has full rational projection of affine dimension four and two height rows. Suppose there are exactly four maximal active supports $J_i$ with distinct deficiency-one directions and irrational cross-ratio. Write $T_i=\bigcap_{j\ne i}J_j$, $R=\bigcup_i T_i$ and $B=\bigcap_i J_i$. Write $P_I$ for the matrix of projected columns on $I$, including the constant coordinate.

Each $J_i$ is the full preimage of the affine span of its projected labels. In fact an active mean lies in the relative interior of the convex hull on $J_i$. Adding any one further label in its affine span permits mixing that label into the mean with a sufficiently small positive weight. The signed representation is unchanged. Maximality precludes such an addition. The flat is proper because the whole projection is hollow in its own generated lattice on the full support. A supporting hyperplane of the whole projected hull at that mean contains its entire positive support. Thus if the flat has dimension three, it is the affine hull of a facet.

Every triple intersection projects to dimension at most one. Otherwise the three incomparable flats would all have dimension three and the three corresponding facets would share a face of dimension at least two. A ridge of a convex polytope lies on exactly two facets, as is seen by taking a transverse planar section.

For each $i$ take a rational-valued local reading independent modulo $P_{J_i}$ and let $\ell_i$ be its linear part on the two heights. Its kernel is precisely the direction of the deficiency-one image. On $D_{T_i}$ all three $\ell_j Y$ for $j\ne i$ are rational valued. If $Y(D_{T_i})$ spans the two-dimensional height plane over $K$, the three forms have rational coordinates in the basis of any two of them. This follows by evaluation on two independent image vectors and rational matrix inversion. Two different triples of this kind would make all four forms rational in the frame of the two shared forms. This contradicts irrational cross-ratio. Hence at most one triple has height rank two. For the others, $Y(D_{T_i})$ has rational dimension at most one, since two independent forms give an injection into $\mathbb Q^2$ with image of $K$-rank at most one.

### A sufficient condition that keeps the readings

Set
$$
L=\bigcap_i\operatorname{col}_{\mathbb Q} P_{J_i},\qquad
A_0=\operatorname{col}_{\mathbb Q}P_B.
$$
Consider the case $L=A_0$ with one prescribed rational gain $b_i$ on each $J_i$, no further nontrivial child kernel equations, and any finite open conditions true at the original array. If one triple has height rank two, there is a rational realization retaining these conditions and the four prescribed gains.

First $D_R=\sum_i D_{T_i}$. To see this, split any relation on $R$ into four vectors supported on the respective $T_i$, distributing the common labels arbitrarily. The projected moment of each piece belongs to $L$. Indeed it is in the column spaces of the other three supports by construction and in that of the missing support by the sum-zero identity. Express each moment using the common columns and subtract that expression from the piece. The corrections sum to a relation supported on $B$, proving the claim.

Normalize the three forms of the rank-two triple to have rational coefficients as above. Every other triple is read by at least two of these forms, so all vectors of $Y(D_R)$ are rational in this frame. Subtract a $K$-linear combination of the projected rows from the heights so that the heights on $R$ are rational. Explicitly, make the heights zero on a basis of the projected columns there. The remaining heights are values on rational relations. All four equations
$$
b_i=\ell_i Y|_{J_i}+\gamma_i P_{J_i}
$$
on $J_i\cap R$ are now rational linear systems for the four pairs of unknown forms $(\ell_i,\gamma_i)$. Keep the heights on $R$ fixed. Each label off $R$ lies on at most two supports. Its two unknown heights can be solved for by zero, one or two independent equations once the forms are chosen, using pivot minors nonzero at the original solution. Thus these heights are rational functions of the linear-system parameters and free entries. Keep the determinants witnessing the independence of each pair of forms nonzero. Include a final invertible change of height basis and an arbitrary addition of projected rows if needed to restore the original open conditions. At the original parameter values these undo the two frame adjustments. Rational specialization preserving the nonzero product now works.

In particular, if $L=A_0$ and the common labels themselves have a nonzero height relation image, either this construction works or all four triple images lie in the same rational line. In the latter case $Y(D_R)$ has rational dimension at most one, so a height basis making it rational exists directly. The same specialization then applies.

Consequently, for $L=A_0$ any failure under these hypotheses has a precise form. Each $Y(D_{T_i})$ has rational dimension at most one. Their sum equals $Y(D_R)$, so (3) forces the four triple images to be independent rational lines and $[\mathbb Q(t):\mathbb Q]=2$. In particular $Y(D_B)=0$. In normalized coordinates $Y(D_R)=(\alpha\mathbb Q(t))^2$ and $Y(H_i\cap D_R)=\alpha\mathbb Q(t)v_i$ for every $i$, by equality of dimensions. If the projection has distinct sites, each $T_i$ must contain at least three collinear sites just to have a nonzero relation.

### Distinct projected sites, with or without a common label

Assume again four maximal active supports in projection dimension four with one prescribed gain each, distinct directions and no nontrivial child kernel equations. Suppose the projected sites are distinct. **Without assuming $L=A_0$**, failure of rational realization forces all of the following.

* The four triple intersections span projective lines through the same projective point. The common point may be at infinity.
* The cross-ratio has degree exactly two and $\dim_{\mathbb Q}Y(D_R)=4$.
* Each $T_i$ has two to four labels. If $B$ is empty then $9\le |R|\le16$. Otherwise $B$ is a singleton, each $T_i$ has three or four labels, and $9\le |R|\le13$.

**Proof.** Write $g=[\mathbb Q(t):\mathbb Q]\ge2$. The common field conclusion after (3) gives $\dim_{\mathbb Q}\ell_i Y(D_R)\ge g$, since $\ell_i$ is nonzero on any of the other three directions. Yet $\ell_i Y(D_{R\cap J_i})\subseteq\mathbb Q$. Thus $R\setminus J_i=T_i\setminus B$ is nonempty. Put $n_i=|T_i\setminus B|$. The dimension difference between $D_R$ and $D_{R\cap J_i}$ is $n_i$ minus the increase of the projected column rank. This increase is at least one by the flat property of $J_i$. It follows that
$$
g-1\le\dim D_R-\dim D_{R\cap J_i}\le n_i-1.
$$
In particular each $T_i$ contains at least two distinct sites. Its projected column space $W_i$ has dimension exactly two by the triple-intersection bound.

Modulo $L$ the images of the four $W_i$ form a direct sum. Indeed, if $\sum_i w_i\in L$ with $w_i\in W_i$, all terms other than $w_j$ belong to $\operatorname{col}P_{J_j}$. Hence $w_j$ belongs there as well and is already in the other three column spaces. Each $W_i$ has nonzero image modulo $L$ by the flat property. Thus $\dim L+4\le5$. If $L=0$ the four two-dimensional spaces would sum directly in dimension five. Consequently $\dim L=1$ and $L\subset W_i$ for all four $i$. This is precisely the projective incidence asserted above. At most one distinct site can represent $L$, so $|B|\le1$.

Choose a nonzero $p\in L$ and a rational vector $a_i$ supported on $T_i$ with $Pa_i=p$. Write $x_i=Ya_i$ using the actual height rows on the labels, and $U_i=Y(D_{T_i})$. Then
$$
Y(D_R)=\sum_i U_i+\operatorname{span}_{\mathbb Q}\{x_i-x_j:i,j=1,\ldots,4\}. \tag{4}
$$
Indeed split a relation into pieces on $T_i$. Each moment belongs to $L$ by the direct-sum argument. Subtract the corresponding multiple of $a_i$ to give a relation on $T_i$. The multiples sum to zero, yielding (4). The reverse inclusion follows from $P(a_i-a_j)=0$.

If $U_i$ has height rank two over $K$, in the frame above the three forms other than $\ell_i$ are rational and every $U_j$ lies in $\mathbb Q^2$. Each difference $x_j-x_i$ is also read rationally by the two forms with indices outside $\{i,j\}$, so is rational in the same frame. This contradicts (3) by (4). Thus every $U_i$ has rational dimension at most one.

Whenever $U_i,U_j$ are distinct nonzero rational lines, $x_i-x_j\in U_i+U_j$. Indeed the two independent forms with indices outside $\{i,j\}$ read $x_i-x_j$ and both lines rationally. The simultaneous inverse image of $\mathbb Q^2$ under that pair of forms has rational dimension two and is already spanned by $U_i,U_j$.

If at most one distinct nonzero line occurs, (4) has dimension at most $1+3=4$. Otherwise join indices for distinct nonzero lines. On the $m$ indices with nonzero lines this graph is connected, since any two equal lines have a common neighbor. Thus differences among these $m$ indices lie in the sum of the $U_i$. The other indices cost at most $4-m$ more dimensions, so (4) again has dimension at most four. Now (3) forces equality and $g=2$.

Finally at least one $U_i$ is nonzero by (4), so at least one $T_i$ has three or more labels. Each $T_i$ has projected affine dimension one and height rank on its relations at most one, hence lifted affine dimension at most two. Restriction preserves admissibility, and [the dimension-two bound](https://arxiv.org/pdf/2612.26343#page=11) gives at most four labels. Distinct triples overlap precisely on $B$ and $n_i\ge2$, giving the stated counts. $\square$

## A six-dimensional obstruction with no repeated projected sites

The scalar equations involving the $b_i$ cannot be dropped. Even when $L=A_0$, a jump can remain in the triple relations after every piece's projected moment has vanished. In the [extended twelve-label example](rigid.md#the-same-obstruction-in-every-dimension-from-five-onward) at $k=4$, the common singleton corner spans $L$, and retaining the binary readings still forces a square root of $-3$. The following variant also removes all repeated projection sites.

Use five nonnegative coordinates of sum four, with two additional height coordinates. Take thirteen distinct projected labels
$$
p_j=4e_j\quad(1\le j\le5),\qquad
q_j=(p_j+p_5)/2\quad(1\le j\le4),\qquad
c_i=\mathbf1-e_i\quad(1\le i\le4).
$$
Support $J_i$ contains all labels with projected coordinate $i$ equal to zero. Prescribe $b_i(p_5)=b_i(c_i)=0$. On $(p_j,q_j)$ for $j\ne i$ prescribe $(0,1)$ at a plus sign and $(1,0)$ at a minus sign in
$$
\begin{pmatrix}
*&+&+&+\\
-&*&-&+\\
+&-&*&+\\
-&-&+&*
\end{pmatrix}.
$$

Let $w_j$ be the height at $q_j$ minus the mean of the heights at $p_j,p_5$. Twice the height part of each reading gives a linear form $L_i$ with $L_i(w_j)=2$ or $-1$ according to the sign. In characteristic zero the first two forms are independent by the entries on $w_3,w_4$. Using them as coordinates gives
$$
w_1=(a,-1),\quad w_2=(2,b),\quad w_3=(2,-1),\quad w_4=(2,2),
\qquad
L_3=(u,1-u),\quad L_4=(r,2r-2).
$$
The entries on $w_1,w_2$ force
$$
u(a+1)=3,\quad 2u+(1-u)b=-1,\qquad
r(a-2)=-3,\quad 2r+(2r-2)b=-1 .
$$
Eliminating $u,r$ yields $(a-2)b=-a-7$ and $2(a+1)b=a-8$. Thus $2b=a+2$ and
$$
a^2+2a+10=0 .
$$
There is no real solution.

Conversely, write $\iota^2=-1$ and use $a=-1+3\iota$, $b=(a+2)/2$, $u=-\iota$, $r=(1+\iota)/2$. Give all corners height zero and give each $q_j$ height $w_j$. If $M_i$ is the set of minus entries in row $i$, prescribe the height of $c_i$ to be
$$
\tfrac12\sum_{j\in M_i}w_j+\eta_i,\qquad 0\ne\eta_i\in\ker L_i .
$$
The affine reading at $(x,y)$ is $L_i(y)/2+\sum_{j\in M_i}x_j/4$. These formulas give exactly the specified binary values.

Every comparison has nonnegative integral projected mean of sum four, so it lies on a coordinate facet. The fifth facet contains just four independent corners. On each of the other four the binary row forces a single level. The upper level projects to three independent points. On the lower level the labels other than $c_i$ project to $p_5$ and one point on each of the three distinct incident edges in the facet. These four projections are affinely independent. To express $c_i$ from them one uses coefficient $1/2$ at each $q_j$ present and $1/4$ at each $p_j$ other than $p_5$, then the remaining coefficient at $p_5$. The height discrepancy is precisely $\eta_i$, so the entire lower level is affinely independent after lifting. This proves algebraic admissibility. It also shows why there are no mandatory child kernel equations for this certificate. On mixed levels the binary reading itself suffices. On a single level the base nullity is at most one, so any further required gain can be realized by a nonvanishing alone.

The four $J_i$ are active because $c_i$ lies in the relative interior of the projected facet and has a signed representation by itself. They are all the maximal active supports. The $w_j$ form a rational basis of $\mathbb Q(\iota)^2$, so a globally rational height form must vanish. Each $J_i$ has deficiency one. Its three $w_j$ with $j\ne i$ are rationally independent, precluding two independent rational readings above the base. The vectors $\eta_i$ and any one of these $w_j$ show that the full height rank on base relations is two.

On each triple the sole base relation has image $w_j$ for the missing index $j$. The four forms have irrational cross-ratio since the slopes of $L_3,L_4$ in the frame of $L_1,L_2$ are $-1+\iota$ and $2\iota$, with ratio $1-\iota$. Finally $B=\{p_5\}$ and $L=A_0=\mathbb Q e_5$ in homogeneous projected coordinates. Thus neither distinct sites nor $L=A_0$ is sufficient for preserving the rows. This example attains $|R|=9$.

Changing the readings resolves this particular example immediately. Give the three families $p,q,c$ respectively the binary height pairs $(0,0),(1,0),(0,1)$. Each family projects to an affinely independent set, so the resulting array is rational and hollow. The size thirteen is far below the size needed for a failure of stabilization.
