# Two primitive tests can force doubly exponentially many copies

**Graviterra** · Independent composition

[Convex geometries](THEOREM.md) · [Copy bounds for fixed scores](BOUNDS.md) · [Restrictions on tests](CHANNELS.md)

Suppose the desired closure is specified first. We may **choose the numerical scores** of the experiment to make recovery as fast as possible. We have just two one-copy tests and all their concatenations. How long can reconstruction still take?

**Result.** Among realizable convex geometries on at most $n$ alternatives with every singleton closed, the worst optimal cutoff in this model is

$$
\boxed{\displaystyle 2^{\,2^{\Theta(n)}}.}
$$

Every dependency in these geometries has a witness of size at most two. The lower bound already concerns two reference alternatives and one additional candidate. It holds for **every** assignment of real scores giving the desired closure. Deciding whether two primitive tests can realize a supplied geometry of this kind is complete for the existential theory of the reals.

The same worst optimal cost holds for total tensor filtrations in dimension two, even when their orientations are unrestricted. The key reduction in Section 8 replaces any separating tensor by a product of linear forms and determinants at the same degree. Section 10 gives a separate criterion for a fixed numerical family against an unlimited set of competitors.

These are written arguments. The upper bound and recognition theorem use classical results on planar order types. We give the lower bound directly, including the step from coordinate size to word length. Large coordinates alone would not prove a long delay.

## 1. A word chooses a rational slope

Assign to each label $i$ a pair of finite real scores $P_i=(x_i,y_i)$. A word with counts $a,b\ge0$ has length $a+b>0$ and score $ax_i+by_i$. For a set of labels observe the maximum of this score. Let $C_N(S)$ consist of labels whose addition to $S$ changes no such maximum through length $N$, and let $C(S)$ impose all lengths. The empty set is closed. We allow **only words in these two tests**.

For a realization, its cutoff is the smallest $N$ for which $C_N(S)=C(S)$ for every $S$. This also equals the first prefix determining all future observations for every comparison between two families. A missed addition gives a counterexample by adjoining that label. Conversely families agreeing on the prefix have each member hidden by the other family on that prefix.

Every singleton is closed exactly when the points are pairwise incomparable in the coordinate order. Thus we can index them by increasing $x$ and strictly decreasing $y$. Write

$$
 r_{ij}=\frac{y_i-y_j}{x_j-x_i}>0\quad(i<j),\qquad
 [i,j,k]=\det(P_j-P_i,P_k-P_i).
$$

For $i<j<k$ the middle label $j$ beats both endpoints on a word exactly when

$$
 a,b>0,\qquad r_{ij}<a/b<r_{jk}.
 \tag{1}
$$

Consequently $j\in C(\{i,k\})$ if and only if $[i,j,k]\ge0$, since the determinant has the sign of $r_{ij}-r_{jk}$. A point outside the two endpoints in the ordering wins on one of the primitive tests.

For a candidate $j$ against any set having points on both sides, take the largest lower bound $r_{ij}$ from its left and the smallest upper bound $r_{jk}$ from its right. The resulting pair gives exactly the same interval of winning slopes as the whole set. For a set on just one side, one primitive test suffices. This proves both the two-premise property and the exact cutoff formula

$$
 N=\max\left(\{1\}\cup
 \left\{\min_{\substack{a,b\in\mathbb Z_{>0}\\r_{ij}<a/b<r_{jk}}}(a+b):
 i<j<k,\ [i,j,k]<0\right\}\right).
 \tag{2}
$$

In particular the cutoff can be read from strict triple comparisons. This formula concerns a fixed realization. The bounds below optimize over all realizations of the same closure.

**Two useful changes of coordinates.**

* A small perturbation $y_i\mapsto y_i+\epsilon x_i^2$ with $\epsilon>0$ preserves the two strict orders and all nonzero determinant signs. It makes every zero determinant on an increasing triple positive, by strict convexity of the square. Thus it preserves the entire closure and gives general position. Any prescribed finite list of strict word comparisons can be retained as well.
* An extra point $P_0$ to the left of all others and sufficiently high gives $[0,i,j]>0$ for every $0<i<j$. In **any** two-score realization of this enlarged closure, label $i$ must lie between $0$ and $j$ since $i\in C(\{0,j\})$. Hence the whole order is fixed up to reversal. Exchanging the two primitive scores reverses the order and preserves word lengths.

The finite-score restriction is harmless here if impossible outcomes are allowed. With closed singletons and at least two labels, a point having a $-\infty$ coordinate must be the unique maximum in the other coordinate. Thus it can never be hidden by a set omitting it. Replacing every $-\infty$ by a sufficiently negative number preserves the strict orders and any finite collection of strict winning words. Previously hidden candidates have finite coordinates and their opponents' scores only increase. Keeping a shortest witness for each nondependency therefore preserves the closure and cannot increase its cutoff.

## 2. Recognition via planar order types

An order type records the sign of every oriented triple of labelled points. It is uniform when no three points are collinear. We use the classical completeness of uniform planar order-type realizability, as stated in [Schaefer, Cardinal and Miltzow, problem CG1](https://arxiv.org/pdf/2407.18006#page=51). For comparison, [Hoffmann and Merckx](https://arxiv.org/abs/1801.05992) study recognition of abstract convex geometries using ordinary point convexity. Here we take the downward convex hull of the scores, where even two-point sets can generate further labels.

**Theorem 1.** Given a finite convex geometry by its pair closures, with closed singletons and every nontrivial membership witnessed by a pair, deciding whether it has a two-score realization is $\exists\mathbb R$-complete.

*Membership.* Use variables for the coordinates. Require $(x_i-x_j)(y_i-y_j)<0$ for each pair of distinct labels. Encode the rule of Section 1 for each triple, using the six possible orders of first coordinates and the determinant sign. This is a polynomial-size Boolean combination of polynomial inequalities. The pair property covers all larger sets.

*An order construction.* Given an alternating sign table $\chi$ on distinct triples, look for a label $0$ for which the others can be ordered $1,\ldots,m$ with $\chi(0,i,j)=+$ for all $i<j$. This can be checked by testing transitivity of a tournament for each choice of $0$. Every realizable uniform table with at least three labels has such a choice. Take a vertex of the convex hull and list the other points in angular order within the angle of less than $\pi$ there.

We record a useful fact. For **any** choice satisfying the sign test, a realization of $\chi$ gives a realization with the specified increasing first-coordinate order and decreasing second-coordinate order. Translate the chosen vertex to the origin and write the other vectors as $q_i$. With $[u,v]=\det(u,v)$ put

$$
 D_i=[q_1,q_i],\qquad L_i=D_i+[q_i,q_m],\qquad
 (X_i,Y_i)=(D_i/L_i,1/L_i).
 \tag{3}
$$

All $L_i>0$. Direct expansion gives

$$
 X_j-X_i=\frac{[q_1,q_m][q_i,q_j]}{L_iL_j}>0\quad(i<j).
$$

The new oriented area on $i,j,k$ is the old one multiplied by $[q_1,q_m]/(L_iL_jL_k)>0$. Insert label $0$ on the far left sufficiently high to give all its required signs. Shear $Y\mapsto Y-MX$ for sufficiently large $M$ to make the second coordinates decreasing. The shear preserves all signs.

*Reduction.* For the order found above, prescribe that for $i<j<k$ only $j$ can enter from the other two, and that it does so precisely when $\chi(i,j,k)=+$. Define the closure of any set to be that set plus all labels prescribed by its pairs. If the table is realizable the order construction and Section 1 realize these data. Conversely the relations involving label $0$ force the specified order up to the permitted swap. After the small square perturbation every increasing triple has exactly its prescribed strict sign. Thus a realization of the data realizes $\chi$.

For completeness the reduction can always output a valid convex geometry. If there is no choice of $0$, or the prescribed operation is invalid, output a fixed negative instance. Extensivity and monotonicity are automatic. An idempotence failure is witnessed by at most four original members, since each of the two intermediate labels uses at most two. A failure of anti-exchange needs at most two original members, since each implication must use the newly added label and at most one other. So validity is checkable in polynomial time. As a fixed negative instance take three leaves and a center that enters from any two leaves, with no other nontrivial implications. This is anti-exchange, and in a two-score realization the center would have to lie strictly between every pair of three leaves in one linear order. ∎

## 3. Upper bound after optimizing the scores

Write $W(n)$ for the maximum over the realizable geometries specified above on at most $n$ labels of their **minimum** cutoff. The minimum exists since the cutoffs are positive integers.

**Theorem 2.** $W(n)\le 2^{2^{O(n)}}$.

Start from any realization on at least two labels, apply the square perturbation and add the extra left point. By the [Goodman–Pollack–Sturmfels grid theorem, as stated in Theorem 2.3 of the compendium](https://arxiv.org/pdf/2407.18006#page=17), this uniform order type has an integer realization in $[0,H]^2$ with $H\le 2^{2^{O(n)}}$.

Apply (3) using the added point as the origin, then discard that point. The $L_i$ are positive integers at most $4H^2$, and $[q_1,q_m][q_i,q_j]$ for $i<j$ is a positive integer at most $4H^4$. After shearing by $M=1+\max_i L_i$ the slopes are

$$
 r_{ij}=M+\frac{L_j-L_i}{[q_1,q_m][q_i,q_j]}.
$$

They are positive rationals with numerator and denominator bounded by a fixed polynomial in $H$. All orders and signs needed for the closure are correct. Between any two such distinct slopes $u/v<w/z$ lies the mediant $(u+w)/(v+z)$. Equation (2) gives a cutoff polynomial in $H$, proving the bound. ∎

## 4. Sparse orientation constraints that force repeated squaring

We next give an elementary source of large coordinate requirements. The use of projective coordinates to force doubly exponential size is classical in order-type theory. For our application the crucial feature is that only **linearly many prescribed triple signs** are needed.

**Lemma 3.** For every $k\ge1$ there are $m=8+4k$ labels and $O(k)$ strict triple signs, realizable in general position, such that any integer realization in $[0,H]^2$ satisfies

$$
 4H^4>2^{2^k}.
 \tag{4}
$$

*Coordinates.* Use homogeneous columns in the plane. Denote a three-column determinant by $[PQR]$, so on affine points with last entry one this is the oriented area used above. Use the reference columns

$$
 A=(1,0,0),\quad B=(0,1,0),\quad O=(0,0,1),\quad D=(1,1,1).
$$

Prescribe $[ABO],[DBO],[ADO],[ABD]>0$ and $[ABP]>0$ for all other labels $P$. In any realization, taking $A,B,O$ as a basis and dividing each coordinate by the corresponding coordinate of $D$ realizes this frame up to positive column scalings. All these changes preserve determinant signs. Every other column can now be scaled to $(x_P,y_P,1)$, with

$$
 x_P=\frac{[PBO][ABD]}{[DBO][ABP]},\qquad
 y_P=\frac{[APO][ABD]}{[ADO][ABP]}.
 \tag{5}
$$

Each comparison of two first coordinates, two second coordinates, or two ratios $x/y$ with positive denominators uses a single triple sign. In the frame the corresponding determinants are

$$
 [PBQ]=x_P-x_Q,\qquad [APQ]=y_P-y_Q,\qquad
 [OPQ]=x_Py_Q-y_Px_Q.
$$

Use $O,D$ for comparisons with zero and one where appropriate.

*Starting scale.* Take two further points $U=(u,v)$ and $V=(w,z)$ in the affine coordinates of this frame, imposing

$$
 0<u<1,\quad v<0,\quad w<0,\quad 0<z<1,\quad [UVO]>0.
$$

The segment $UV$ meets both positive coordinate axes at intercepts strictly below one. Indeed the intercepts are $(uz-vw)/(z-v)<u$ and $(uz-vw)/(u-w)<z$, both positive. Take $P_0,Q_0$ in the open positive quadrant on the same side of this line as $O$, with $x_{P_0}<y_{P_0}$ and $y_{Q_0}<x_{Q_0}$. The latter comparisons use $[OP_0D]$ and $[OQ_0D]$. Both coordinate sums are less than one, so

$$
 h_0=\max(x_{P_0},y_{Q_0})<1/2.
$$

*Iteration.* For each $j=0,\ldots,k-1$ introduce four positive-quadrant points $R_j,S_j,P_{j+1},Q_{j+1}$ with

$$
\begin{aligned}
 x_{R_j}&<x_{P_j},& y_{R_j}&>1,\\
 y_{S_j}&<y_{Q_j},& x_{S_j}&>1,\\
 y_{P_{j+1}}&<y_{Q_j},&
 \frac{x_{P_{j+1}}}{y_{P_{j+1}}}&<\frac{x_{R_j}}{y_{R_j}},\\
 x_{Q_{j+1}}&<x_{P_j},&
 \frac{y_{Q_{j+1}}}{x_{Q_{j+1}}}&<\frac{y_{S_j}}{x_{S_j}}.
\end{aligned}
$$

Each row requires only a constant number of signs. The choices are feasible successively by taking the appropriate coordinates small. They imply

$$
 h_{j+1}=\max(x_{P_{j+1}},y_{Q_{j+1}})
 <x_{P_j}y_{Q_j}\le h_j^2,\qquad
 0<x_{P_k}<2^{-2^k}.
$$

For existence at the first step one may use $U=(1/2,-1/8)$ and $V=(-1/8,1/2)$ and choose the first positive points close to $O$. The inequalities are open, so finitely many accidental collinearities can be avoided. To place all columns, including $A,B$, in one affine chart, replace the last coordinate $Z$ by $Z+\epsilon(X+Y)$ for sufficiently small $\epsilon>0$ and divide each column by its new positive last coordinate. This preserves every sign.

Finally in an integer realization each affine determinant has absolute value at most $2H^2$. The positive ratio $x_{P_k}$ in (5) is at least $1/(4H^4)$, proving (4). ∎

## 5. Turning a short word into a small integer realization

An upper bound on integer coordinate size gives short words by mediants. The reverse implication needs extra work. A dependency $j\in C(\{i,k\})$ says that no slope separates $j$ from its two opponents. It gives no rational number between the slopes in the reverse order. The following construction supplies one using two additional labels.

**Lemma 4.** Take $m$ points realizing a list of $s$ strict triple signs in general position. There is a two-score geometry on at most $m+2s+1$ labels, with closed singletons, such that any two-score realization having cutoff $N$ gives an integer realization of the prescribed signs in

$$
 [0,(3N)^{2m}]^2.
$$

*Proof.* First rotate the given points to have distinct first coordinates, order them by those coordinates, and shear to make the second coordinates strictly decreasing. Rewrite each prescribed sign on its increasingly ordered triple $i<j<k$, accounting for the parity of the permutation.

For a prescribed negative sign, $r_{ij}<r_{jk}$ and $j$ is outside the closure of $\{i,k\}$. The cutoff will therefore supply an intervening rational of cost at most $N$.

For each prescribed positive sign, choose two new labels $u,v$ just to the left and right of $j$, with

$$
 i<u<j<v<k,\qquad
 r_{jk}<r_{uj}<r_{jv}<r_{ij}.
 \tag{6}
$$

Choose the two intermediate slopes first, then place the points at sufficiently small positive distances from $j$ on the specified lines. This preserves the strict coordinate orders even when several pairs are added at the same $j$, by placing each new pair closer than all existing points in both coordinates. The enlarged closure contains the three facts

$$
 j\in C(\{u,k\}),\qquad j\notin C(\{u,v\}),\qquad j\in C(\{i,v\}).
$$

Finally add one high leftmost point to force the entire order as in Section 1. Define the geometry by these scores on the enlarged set.

Consider any two-score realization of that geometry, exchanging its two coordinates if needed. Its order is now fixed. For a positive triple, the three facts above and the cutoff give

$$
 r_{jk}\le r_{uj}<a/b<r_{jv}\le r_{ij},\qquad a,b>0,\qquad a+b\le N.
$$

Thus even if the outer inequalities have become equalities, we still get a **strict** rational comparison between the original slopes. A negative triple gives the opposite strict comparison directly.

Freeze one such rational for each prescribed sign. On the original $m$ labels alone, require their two strict coordinate orders and the comparisons with these rationals. This is a feasible system of strict homogeneous **linear** inequalities in $2m$ variables. For example

$$
 r_{ij}<a/b\quad\Longleftrightarrow\quad
 a(x_j-x_i)-b(y_i-y_j)>0.
$$

Every feasible point satisfies all the prescribed determinant signs. The inequalities involve only differences, so translate to nonnegative coordinates and rescale until each positive left side is at least one.

The resulting closed polyhedron has a vertex. Minimize the coordinate sum, whose nonnegative sublevel sets in the orthant are compact, then take a vertex of the compact minimizing face. At that vertex use $2m$ independent tight constraints. The coefficient matrix is integral, with at most four entries of magnitude at most $N$ in each row and right sides zero or one. Cramer's rule followed by common scaling by the absolute determinant gives nonnegative integer coordinates. Each numerator determinant is bounded by $(3N)^{2m}$ by the row norm bound, even after replacing a column by the right side. The signs survive the positive common scaling. ∎

## 6. The optimal worst-case cutoff

**Theorem 5.** $W(n)=2^{2^{\Theta(n)}}$.

*Proof.* Apply Lemma 4 to the signs of Lemma 3. There are $m=8+4k$ original labels and $O(k)$ signs, hence at most $O(k)$ labels in the enlarged geometry. Any realizing pair of scores with cutoff $N$ must satisfy

$$
 4(3N)^{8m}>2^{2^k},\qquad
 \log_2(3N)>\frac{2^k-2}{8m}.
$$

This forces $N\ge 2^{2^{\Omega(k)}}$. Taking $k$ proportional to $n$ with a sufficiently small constant gives the lower bound for all sufficiently large $n$. Theorem 2 gives the matching upper bound. ∎

By (2), for every numerical realization of a hard geometry, some pair and one additional candidate agree on all shorter words and separate only at that realization's cutoff. The particular triple may depend on the realization.

**Precision consequence.** Translate and rescale both scores by a common positive scale so their ranges are at most one. This leaves the closure and cutoff unchanged. For a hardest triple with $N>1$, let $p$ be the fraction of copies assigned to the first test. The candidate's advantage per copy over the better endpoint is the minimum of two affine functions of $p$, each with slope of magnitude at most two. It is nonpositive on the entire grid of mesh $1/(N-1)$ because every point of that grid is available one degree earlier. Its maximum is therefore at most $1/(N-1)$, by rounding to the nearest grid point. This bounds an exact score margin. It makes no sampling assumption.

**Scope.** A larger collection of primitives can represent the very same geometry in degree one by the [finite classification](THEOREM.md#2-the-finite-classification). The construction also gives an example for total tensor filtrations split in a common two-dimensional basis, over any field. Assign the two scores as the two weights. Each basis word then appears up to its corresponding maximum, so equality of all cuts in that degree is exactly equality of the word maxima.

## 7. Allowing arbitrary orientations of flags in a plane

The preceding construction uses a common basis. Could a different choice of lines in the same plane remove the high cost? We can force a common basis on a large enough subfamily using only closure relations.

Use [total-weight tensor cuts](FILTRATIONS.md#1-two-ways-of-recording-levels) of decreasing filtrations with two finite real weights $\alpha_F\ge\beta_F$, over any field. A flag with unequal weights has a distinguished top line. A flag with equal weights has top space the whole plane. A multilinear test $T$ scores the largest weight $b_F(T)$ of a basis word on which it is nonzero, in an adapted basis. Scores add under tensor products. Thus membership in a closure is equivalent to the score comparisons on all multilinear tests. A word model in a shared basis gives exactly the same comparisons of families as the cuts in that basis.

**Lemma 6.** Suppose $G\in C(\{L,H\})$, $G$ belongs to neither singleton closure, and $\alpha_G\ge\alpha_H$. Then $G$ and $L$ have the same distinguished top line.

*Proof.* We must have $G^{\alpha_G}\subseteq L^{\alpha_G}$. Otherwise some linear form $f$ scores $\alpha_G$ on $G$ and strictly less on $L$. Its score on $H$ is at most $\alpha_G$. Choose a test $g$ separating $G$ from $H$. Then $f^{\otimes m}\otimes g$ separates $G$ from both for large $m$, a contradiction. The cut of $L$ here cannot be the whole plane, since that would imply $G$ is hidden by $L$ alone. Both spaces must therefore be the same line. ∎

**Theorem 7.** There are geometries on at most $n$ labels with closed singletons and only pair dependencies for which the optimal cutoff among **all** two-dimensional flag realizations is at least $2^{2^{\Omega(n)}}$. They admit a realization in a common basis.

*Proof.* Take a hard two-score realization from Section 6. Put it in general position as in Section 1. Replace each label by two nearby points, still strictly ordered in opposite ways in the two coordinates. Make them close enough that every choice of one representative per label preserves the strict order and every original triple sign. Thus every such choice gives the original closure on the selected labels.

Add two labels $L,R$ outside this order, so that for any two interior labels $i<j$,

$$
 i\in C(\{L,j\}),\qquad j\in C(\{i,R\}).
 \tag{7}
$$

Indeed take $R$ just below all second coordinates and so far to the right that all $r_{jR}$ are smaller than every interior slope. Then take $L$ to the left and sufficiently high for every required left inequality. This defines a realizable geometry of twice the old size plus two.

In any flag realization of this geometry, fix the original indexing. For each $i<j$, either $\alpha_i\ge\alpha_j$, in which case $i$ shares the top line of $L$ by Lemma 6, or $\alpha_j\ge\alpha_i$, in which case $j$ shares the top line of $R$. Hence **at most one** interior label lacks a distinguished line in common with either outside label. Choose one representative of every original label avoiding that exception. Their top lines belong to a set of at most two lines, so the selected flags split in a common basis. They realize the original geometry on the selected labels. Their cutoff is at least the two-score lower bound, and restricting a realization to a subset cannot increase its cutoff. The enlargement costs only a constant factor in the number of labels. ∎

## 8. Exactly which tests suffice for arbitrary flags in a plane?

There is also an exact reduction for a given arrangement, even if many distinct top lines occur. The result holds at **each degree** and in every characteristic.

**Theorem 8.** To compare sums of total-weight tensor cuts of finite families of flags in a plane, it suffices to use products of linear forms and the alternating determinant. Keep the original costs, one and two respectively. For a fixed finite collection of flags one needs only one linear form with kernel each distinct top line, plus a form whose kernel is none of these lines if such a line exists.

*Proof.* Assign each equal-weight flag an arbitrary line when choosing a basis. For a nonzero $n$-linear test $T$ and any line $L$, write $q_L$ for the minimum number of second letters among the words on which $T$ is nonzero, in a basis starting on $L$. Equivalently it is the least number of unrestricted slots needed for a nonzero evaluation with all other slots constrained to $L$. This shows independence of basis. For a flag with top line $L$ and weights $\alpha\ge\beta$,

$$
 b_F(T)=n\alpha-(\alpha-\beta)q_L.
 \tag{8}
$$

Fix a candidate with assigned line $C$. We will produce a product of the same degree attaining its score and no larger on every alternative.

Choose a candidate basis word attaining $q_C$ and put the vector variable $X$ into its first-letter slots and $Y$ into its second-letter slots in $T$. This gives a nonzero formal polynomial $P(X,Y)$ of bidegree $(n-q_C,q_C)$. Write

$$
 P(X,Y)=\det(X,Y)^k Q(X,Y)
$$

with $k$ maximal. Then $k\le q_C$, and $R(X)=Q(X,X)$ is a nonzero binary form of degree $n-2k$. Indeed, if it were formally zero, bihomogeneity would give $Q(X,tX)=0$ identically. Localizing at the first coordinate of $X$ and substituting $Y_2=X_2Y_1/X_1$ proves divisibility by the determinant there. The determinant is irreducible and does not divide $X_1$, so divisibility holds in the original polynomial ring.

In coordinates adapted to any $L$, each monomial of $P$ has combined degree at least $q_L$ in the two second coordinates $X_2,Y_2$. The determinant is homogeneous of degree one in these coordinates, and least degrees add in a polynomial domain. Therefore $R$ vanishes to order at least $(q_L-k)_+=\max(q_L-k,0)$ on the projective point $L$. Its distinct linear factors give

$$
 \sum_{L}(q_L-k)_+\le n-2k,
$$

where the sum need only run over the distinct assigned lines in the comparison.

Now use $k$ determinant blocks and $(q_L-k)_+$ one-slot forms vanishing on each such $L$. Fill the remaining slots with forms nonzero on $C$. Each determinant block requires exactly one second letter for any line. Thus the new product requires at least $q_L$ second letters at each $L$ and exactly $q_C$ at $C$. Equation (8) proves the desired score comparison. If a sum fails to contain a cut, start with a separating test and a candidate member on which it is nonzero at that cut. Its replacement still separates at the same degree. Finally single-slot scores depend only on which distinguished top line the kernel equals. Equal-weight flags give the same score for every nonzero linear form. ∎

This proof uses formal polynomial identities and never divides by a factorial. It gives a direct finite test alphabet for any fixed finite set of planar flags, even when they have no common basis. For a label with weights $\alpha,\beta$, the determinant score is $\alpha+\beta$. The linear scores are all $\alpha$ except for the kernel equal to its top line, which gives $\beta$. In particular the exact closure and cutoff on these labels depend on the weights and on **which top lines coincide**. They are independent of all further projective data.

**Finite cross-check.** Over $\mathbb F_2$ there are three lines. I enumerated the $3,15,255,65535$ nonzero multilinear forms in degrees one through four respectively. For each form compute the three minima $q_L$ by evaluating on basis words in the bases $(e_1,e_2),(e_2,e_1),(e_1+e_2,e_1)$. For each possible candidate line, check for an entrywise dominating triple with equality at that candidate among

$$
 (k+a,k+b,k+c),\qquad 2k+a+b+c=n,\quad k,a,b,c\in\mathbb Z_{\ge0}.
$$

Every comparison passed. This checks the replacement step in these four degrees.

## 9. Matching upper bound for arbitrary planar flags

The preceding reduction also permits a sharp bound when the flags need not split in a common basis, and the closure need not have closed singletons or the two-premise property.

**Theorem 9.** Fix any field. Among all closures on at most $n$ distinguishable labels realizable by planar flags with finite real weights over that field, the worst minimum cutoff is $2^{2^{\Theta(n)}}$. The optimization allows arbitrary top lines. The upper bound can retain the original assignment of lines, choosing one arbitrarily for each equal-weight flag.

Theorem 7 gives the lower bound. For the upper bound we need to control the numerical size of one realization. The key is that all the necessary determinant conditions have degree at most **two**, even with many lines.

### Finding an open set of parameters

Fix a realization and the assigned lines $L_i$. Use the finite alphabet from Theorem 8, taking one linear form for each assigned kernel and one for an unused kernel if available. Include the determinant. Divide each primitive score by its cost. Membership of label $i$ in the closure of a nonempty set $S$ means its vector of normalized scores is dominated by a convex combination of those of $S$. This follows by separation with a nonnegative normal, rational approximation, and clearing denominators including the costs.

For each nontrivial membership choose a minimal witnessing subset and a dominating probability vector on it. Every coefficient on this subset is positive by minimality. Take a total order whose prefixes are closed, available by the [finite classification](THEOREM.md#which-generators-survive). Some witness ranks strictly later than the candidate. Thus for sufficiently large $M$, the numbers $g_i=M^{\operatorname{rank}(i)}$ satisfy every chosen domination **strictly** with its fixed probabilities. Finitely many choices are involved.

Translate both weights of flag $i$ by $\epsilon g_i$. Every normalized primitive score increases by exactly $\epsilon g_i$, so all the chosen dominations become strict. Choose $\epsilon>0$ small enough to preserve a fixed strict separating word for each nonmembership. Small further perturbations now preserve the whole closure. In particular every pair of weights can be made strictly decreasing, still on the assigned lines. We therefore have a nonempty open set of parameters realizing the same closure.

### Why only quadratic signs matter

Write $\delta_i=\alpha_i-\beta_i>0$ and use the invertible parameters

$$
 p_i=1/\delta_i,\qquad q_i=\alpha_i/\delta_i.
$$

Let $c$ count the primitive tests, with $c_*$ the determinant count and $c_{L_i}$ the count of linear forms killing $L_i$. The length is $l(c)=2c_*+\sum_L c_L$. The score at label $i$ minus a real threshold $h$, multiplied by $p_i$, is

$$
 Z_i(c,h)=q_i l(c)-c_{L_i}-c_*-p_i h.
$$

A label $i$ separates from a nonempty $S$ exactly when the following strict homogeneous linear system in $(c,h)$ is feasible over the reals,

$$
 c_j>0\ \text{for every test},\qquad
 Z_i(c,h)>0,\qquad -Z_s(c,h)>0\ (s\in S).
 \tag{9}
$$

Indeed a strict winning word allows a threshold in the gap and small positive perturbations of zero counts. Conversely approximate a strict solution by rationals and scale to integral counts.

Feasibility of a strict system $Az>0$ is determined by the signs of all square minors of $A$. To see this, such a vector exists exactly when zero is outside the convex hull of the rows, by strict separation. If there is a nonzero nonnegative dependence of the rows, take one with smallest support. On that support the dependence space is one-dimensional, since an independent second dependence would let us vary coefficients until a positive one first becomes zero. For $r$ rows in a minimal dependence the rank is thus $r-1$. This rank and a choice of $r-1$ independent columns are detected by minors, and the signed cofactors on these columns give the dependence up to scale. Their signs test positivity. A zero row is detected separately.

In (9) the matrix is a constant integer matrix plus two rank-one updates. The first inserts the signed $q_i$ multiples of the length row, the second the signed $p_i$ multiples of the threshold coordinate. In a determinant expansion, two rows contributed by the same update give zero. Thus **all minors are integer polynomials of degree at most two** in the $2n$ parameters. Over all $i,S$ there are at most $2^{O(n)}$ minors, since each matrix has $O(n)$ rows and columns. The determinant expansion bounds coefficient magnitudes by $2^{O(n\log n)}$.

### From an open sign region to short words

Inside the open parameter set avoid the zero sets of all minors that are not identically zero. Prescribe their resulting strict signs and require $p_i>0$. Every point of this region gives the same closure by (9).

We detail the size estimate using [Jeronimo, Perrucci and Tsigaridas, Theorem 1](https://arxiv.org/pdf/1112.0544#page=2) on the absolute value of a nonzero polynomial minimum on a compact connected component of a basic closed semialgebraic set. For our strict inequalities $f(z)>0$ homogenize each to degree two, writing $t^2f(w/t)$, and also require $t>0$. Rescale a solution into the unit box $[-1,1]^{2n+1}$. Maximize a common slack $0\le u\le1$ by requiring each homogenized left side and $t$ to be at least $u$. This compact problem has positive optimum. Apply the cited theorem to $-u$ on the component containing a maximizer. With $2n+2$ variables, degree two, $2^{O(n)}$ constraints and integer coefficient magnitudes at most $2^{O(n\log n)}$, it gives

$$
 u_{\max}\ge 2^{-2^{O(n)}}.
$$

Indeed in that theorem the exponent for degree two grows singly exponentially in the variable count, and the logarithm of the base is polynomial in $n$. All first derivatives on the box are bounded by $2^{O(n\log n)}$ by the coefficient bound. Rounding $w,t$ to a sufficiently fine common grid therefore preserves strictness with denominator at most $2^{2^{O(n)}}$. Dividing by $t$ gives rational $p_i,q_i$ with common denominator and absolute numerators bounded by the same form of estimate.

Finally for every nonmembership against a nonempty $S$, replace the strict inequalities in (9) by lower bounds one after rescaling. A vertex exists by minimizing the sum of counts. Counts are positive, and the two opposite threshold bounds keep $h$ bounded on each sublevel of this sum. Clear denominators and apply Cramer's rule at a vertex as in Lemma 4. The matrices have size $O(n)$ and entries at most $2^{2^{O(n)}}$ in absolute value. Their determinants, and hence the integral word lengths after common scaling, are still bounded by $2^{2^{O(n)}}$. This bounds all required words in one realization, proving the theorem. ∎

The field affects which coincidences of top lines are possible. No step in this bound requires enlarging it.

**Recognition with freely chosen lines.** For any fixed field, deciding whether a finite list of required memberships and nonmemberships can hold for planar flags is $\exists\mathbb R$-complete. The list can be restricted to statements about singleton and pair premises. Here only the listed comparisons are prescribed.

For membership in the complexity class, encode the assigned lines by colors, with a palette of size the smaller of $n+1$ and the number of lines available. Represent a color choice by zero-one variables summing to one per label. Include a test for each color and the determinant. Unused colors all give identical scores. Every such coloring can be realized by actual lines. Require $\alpha_i\ge\beta_i$ and use the primitive scores from Section 8, which are polynomial in these variables and the color indicators. For each required membership use convex domination with a probability vector. For each required nonmembership use strict separation with a nonnegative real normal. Rational approximation of a strict normal suffices to produce an actual word. This gives a polynomial-size existential formula.

For hardness take the order-type reduction of Section 2. Duplicate each label and add $L,R$ as in Section 7. Require all singleton closures to be trivial and impose (7) for all ordered interior pairs in the intended order, putting each pair of copies consecutively. For every original increasing triple impose its middle-label verdict for all choices of one representative of each of the three labels. A realizable order type supplies a common-basis solution by the construction of Theorem 7. Conversely, Lemma 6 supplies a simultaneous choice of one copy per label in a common basis. The original leftmost label forces the order by Section 2, so the resulting verdicts realize the order type after the square perturbation. All lists have polynomial size. A source instance failing the initial order test can be sent to any contradictory list.

## 10. A finite reference against all planar flags

The preceding optimization allowed changing the numerical realization of a fixed finite geometry. Now **fix** the reference flags numerically and allow arbitrary new flags. The answer can be infinite.

Let $\mathcal F$ be a finite nonempty reference family of full planar flags with finite real weights. Partition possible candidate top lines into the distinct reference lines and one class for all remaining lines, if any. For each class choose a representative $L$. A flag of equal weights is independent of the chosen line. For the comparison with $L$, use the alphabet of Theorem 8 on the reference lines and $L$, including an unused kernel if available. All lines in the same class give identical comparisons by relabelling kernels.

Let $s_F$ be the vector of primitive scores of $F$ on this alphabet, with the determinant score $\alpha_F+\beta_F$ left unnormalized. For candidate weights $z=(\alpha,\beta)$ write $s_L(z)$ for the corresponding vector, linear in $z$. Define

$$
 P_L=\left\{z:\alpha\ge\beta,\quad
 s_L(z)\le\sum_{F\in\mathcal F}p_Fs_F
 \text{ for some }p_F\ge0,\quad \sum_F p_F=1\right\}.
$$

By Theorem 8 and finite-dimensional separation, this is exactly the all-degree set of hidden weight pairs on $L$. It is a full-dimensional polyhedron, since it is a linear projection of a polyhedron and contains all sufficiently low, strictly ordered pairs. Through a finite degree $N$ replace the convex domination by

$$
 c\cdot s_L(z)\le\max_{F\in\mathcal F}c\cdot s_F,\qquad
 c\ge0\text{ integral},\quad 1\le l(c)\le N.
 \tag{10}
$$

**Theorem 10.** A finite prefix of actual cuts determines every later cut among arbitrary competing families of planar flags if and only if, for every class $L$, every facet of $P_L$ other than the order wall $\alpha=\beta$ is attained by some integer test (10). Here attainment means the same oriented supporting line, including its offset.

*Proof.* If the candidate sets stabilize, a finite list of half-planes describes each $P_L$. At a relative interior point of a facet away from the order wall, some test inequality must be tight. Its boundary contains the facet. Conversely, if all such facets are attained, the finite maximum of their test costs gives stabilization because a polyhedron is the intersection of its facet half-spaces. There are only finitely many line classes. The [forcing argument for actual cuts](INFINITE.md#5-a-finite-flag-reference-against-arbitrary-competitors) makes this one-sided stabilization equivalent to finite determination. ∎

**Rational weights always suffice for a finite cutoff.** With rational reference weights, $P_L$ is rational. For a facet $\nu\cdot z\le h$ take $\nu$ rational, nonnegative, with coordinate sum one. Such a normal exists away from the order wall because the other constraints are downward in both coordinates. Realizing this facet by normalized real counts is the linear feasibility problem

$$
 c\ge0,\quad l(c)=1,\quad c\cdot s_L(z)\equiv\nu\cdot z,\quad
 c\cdot s_F\le h\quad(F\in\mathcal F).
$$

It is feasible. Indeed at a relative interior point $z_0$ of the facet the largest value of $c\cdot s_L(z_0)-\max_F c\cdot s_F$ over the compact normalized count simplex must be zero. A strictly negative maximum would give an interior point by continuity. A maximizing test supports the facet and its normal has coordinate sum one, so it solves the displayed system. This also proves the asserted nonnegativity of the normal. A feasible rational linear system has a rational solution. Clear denominators.

**Why the offset and the available tests matter.** Take two distinct lines with weights $(1,0)$ and $(\sqrt2,0)$, respectively, and a candidate on a third line. In the basis of the first two lines its top vector has both coefficients nonzero. The $n$-fold tensor of that vector has every basis word present. Thus its top cut is covered exactly when

$$
 \alpha\le\min_{0\le j\le n}\max(j/n,\sqrt2(1-j/n)).
$$

In that case the whole tensor space is already present at the candidate's highest level, so every lower cut is covered too. In the limit the bound is $\alpha\le\sqrt2/(1+\sqrt2)$, with rational normal $(1,0)$. The unique minimizing frequency is irrational, so no finite degree attains the bound. This is a failure of finite determination with just two fixed reference flags, witnessed on a single fixed third line.
