# Reconstruction by endomorphisms and the center of the raw cuts

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $V$ be **any** faithful complete realization of the seven-reading diagram. Thus all meets are literal intersections and vectors are complete for the metric of least supports. We impose no cardinality bound. Use the following notation.

* $D_{\rm fin}$ consists of the raw weighted cuts and all finite rational constructions. Its rank completion is $D$. Its closure under arbitrary intersections in each arity is denoted by $D_\cap$. Each such intersection is already a countable decreasing intersection of finite constructions.
* $E_{\rm cut}$ and $E_D$ consist of rational endomorphisms preserving the respective sets of predicates by inclusion on every tuple. Preserving raw cuts is equivalent to preserving $D_{\rm fin}$. A prime on a ring of endomorphisms denotes its commutant in all rational endomorphisms of $V$.
* $A$ is the algebra of total graph labels of $D$ and $A_\cap$ is the subset whose graphs belong to $D_\cap$. For a tuple $x$ let $\sigma(x)$ be its least label in $D$ and $\tau(x)$ the intersection of all finite constructions containing it. We regard each label as a subspace of the appropriate power of $V$.

**Theorem.** The following equalities hold, with a single endomorphism acting on every coordinate of a tuple.
$$
\begin{array}{c|c|c|c}
 E & \{T x:T\in E\} & E' & Z(E) \\ \hline
 E_D & \sigma(x) & A & C(D) \\
 E_{\rm cut} & \tau(x) & A_\cap & C(D)\cap A_\cap
\end{array}                                                       \tag{1}
$$
In particular $A_\cap$ is an algebra. In either row the **closed rational subspaces** in each arity stable under $E$ are precisely the corresponding label space, $D$ or $D_\cap$. Closure here refers to vectors with the original least-support metric. No closure of the displayed orbits is needed. These are endomorphism orbits, so they include zero.

In the Gaussian problem $C(D)=L^0(X,\mu;B)$ by [depth compatibility](DEPTH.md). The central projections of $E_{\rm cut}$ are exactly the chamber events having a representative with boundary of measure zero. In particular
$$
                 Z(E_{\rm cut})\ \subsetneq\ Z(E_D).               \tag{2}
$$
Both rings are determined by the observations up to the natural identification of their graphs. This conclusion is compatible with very different noncentral fields of operators on different realizations.

## 1. An extension argument with no rank estimates on the map

Take $\mathcal P=D$ or $D_{\rm fin}$. Suppose $x,y\in V^m$ and $y$ belongs to every $\mathcal P$-label containing $x$. The prescription $x_i\mapsto y_i$ is well defined and linear on their span because rational linear equations are labels. It preserves every $\mathcal P$-membership on tuples from the span by taking rational preimages.

Extend any such partial map $f$ with domain a rational subspace $F$ by one vector $v\notin F$. Prescribe for its value $w$ all conditions
$$
                 (f(u),w)\in P\quad\text{whenever }(u,v)\in P,
                   \qquad u\in F^a,\quad P\in\mathcal P_{a+1}.
$$
Every finite list is satisfiable. Combine the conditions and project off the last coordinate. The result is a $\mathcal P$-condition on a finite list from $F$, which holds after applying $f$. The conditions on $w$ are cosets of distinguished subspaces. The [complement theorem](COMPLEMENTS.md) and [coset argument](COMPLETE.md#1-two-forms-of-completeness) give a simultaneous solution. Rational preimages again prove that the extended map on $F+\mathbb Qv$ preserves all the required memberships. Extending along a basis proves both orbit formulas.

## 2. Recovering graphs and all closed invariant subspaces

Write $R(x)=\sigma(x)$ or $\tau(x)$ according to the row. If a rational subspace $L\le V^m$ is stable under $E$, then it contains $R(x)$ for every $x\in L$. Hence $L$ is their algebraic sum. Their join $J$ in $D$ is their metric closed sum. Indeed one can choose finite sums $P_i$ increasing in $J$ with ranks tending to $r(J)$. A distinguished complement of $P_i$ in $J$ has rank $r(J)-r(P_i)$, so each element of $J$ can be approximated by elements of $P_i$. Every label is closed by least supports and strict rank. Thus a closed $L$ is in $D$ in either case.

If $T$ commutes with $E$, its graph is stable under $E$. It is automatically a label even without imposing closedness. Every finite sum of the $R(x)$ for points of the graph is contained in the graph, hence has zero vertical intersection. This property passes to $J$ by rank continuity. Since $J$ contains the entire graph of a total map, the vertical test implies equality. Conversely a graph stable under $E$ is the graph of a map commuting with $E$.

It remains to see which labels $L\in D$ are stable under $E_{\rm cut}$. Every $D_\cap$-label is stable. For the reverse implication there is a tuple $x\in L$ satisfying
$$
       x\in P\in D_{\rm fin}\quad\Longrightarrow\quad L\subseteq P.   \tag{3}
$$
This is the single-tuple version of the [total-axis construction](CUTS.md#2-many-vectors-with-independent-behavior-on-finite-constructions), with $L$ in any arity. Here are the details. Take countably many tuples $x_j\in L$ whose supports have join $L$, by faithfulness and finite rank. Write every label as a measurable function of the total with values in the centered diagram by [factorization](TOTAL.md). On countably many compact sets covering almost all the axis, each particular $\sigma(x_j)$ is continuous, using Lusin's theorem separately for each $j$. Every finite construction $P$ is continuous off a finite set on this axis. If $\sigma(x_j)\nsubseteq P$, the positive deficit
$$
       r(\sigma(x_j)(h))-r(\sigma(x_j)(h)\cap P(h))
$$
is strictly positive throughout a positive-measure intersection of one of those compact sets with a rational open interval. Partition the total axis into countably many measurable cells each meeting **every** such positive-measure compact-set and interval intersection in positive measure. There are only countably many sets to split, even allowing all $P$. Successive applications of Baire in the nonatomic measure algebra give this partition as in the cited construction. Paste $x_j$ on cell $j$. A finite construction containing the resulting $x$ must contain every $\sigma(x_j)$, proving (3).

The orbit of this $x$ under $E_{\rm cut}$ is therefore the intersection of all finite labels containing $L$. If $L$ is stable it equals this intersection. This proves both assertions for the second row. In the first row, $E_D=A'$ by [the module description](MODULES.md). In either case an element of $A$ preserves every raw cut exactly when it belongs to $C(D)=Z(A)$ by [the graph test](RIGIDIFICATION.md#4-consequences). Intersecting the commutant with $E$ proves the center columns in (1).

## 3. Which central events are intersections of finite constructions?

Write $X=\{x_1>x_2>x_3\}$ for the open [chamber](CHAMBER.md). All closures and boundaries here are relative to $X$. For a measurable event $F$ write $z_F$ for its central idempotent. Then
$$
 \boxed{\,z_F V\in D_\cap\quad\Longleftrightarrow\quad
                F\text{ agrees almost everywhere with a closed set}.\,}       \tag{4}
$$

**Necessity.** Write $z_F V=\bigcap_j P_j$ with $P_j$ finite constructions decreasing. By the [nearby-shape estimate](CHAMBER.md#2-matching-nearby-shapes) the local rank $p_j(x)=r_x(P_j)$ has a continuous version off finitely many pure total threshold planes. This estimate applies to real weights and thresholds. Give it the value one on those planes. Its locus of value one is then relatively closed since the complement is open. Each of these closed sets contains $F$ up to a null set. Their intersection misses the rest up to a null set, since $p_j$ decrease almost everywhere and have integrals tending to $\mu(F)$.

**Sufficiency.** Call an open event approximable from inside if its full summand is a join of finite constructions contained in that summand. All open half-lines in $x_1,x_3$, and in $H=x_1+x_2+x_3$ have this property. For $H$ use the raw test. For the others use the [finite bin terms](SPECTRUM.md#4-recover-the-end-coordinates) with two adjustments.

* For $x_3>t$, use the upper tilted construction at $t+3\delta$ with mesh $\delta$. It vanishes on $x_3<t$ and its missing rank on $x_3>t$ is at most the boundary band mass and the tails outside the chosen square. For $x_1<t$ use the lower tilted construction at $t-3\delta$.
* At the unshifted threshold $t$, **add the part outside the square** to the finite construction. The exterior of the square is a finite union of coordinate half-space tests. The resulting sum contains the whole desired summand, $x_3\ge t$ or $x_1\le t$, and its excess rank tends to zero as the square grows and the mesh shrinks. Apply stage annihilation in the aligned monomial pairing. It sends finite constructions to finite constructions, is a rank isometry, and takes a highest-weight summand to its complementary summand by [the annihilator argument](SPECTRUM.md#5-both-signs-the-middle-coordinate-and-the-centered-part). This gives inside approximants for $x_3<t$ and $x_1>t$.

The threshold boundaries have measure zero. Finite intersections still have inside approximants, by intersecting approximants and using continuity in rank. Countable unions do too by taking joins. The three coordinates $x_1,x_3,H$ are an invertible linear coordinate system, so this includes every relatively open set. Apply annihilation once more to the inside approximants of the complement of a closed set. The annihilator of a general chamber event is its complementary event, first for boxes and then by continuity. This proves (4).

The graph of $z_F$ belongs to $D_\cap$ exactly when both $z_F V$ and $(1-z_F)V$ do. In one direction use the substitutions $(x,x)$ and $(x,0)$ in the graph, and in the other use $y\in z_F V$ and $x-y\in(1-z_F)V$. Two complementary events both admit closed representatives exactly when either admits a representative with null boundary. Indeed closed representatives cover the chamber, since every nonempty open set has positive measure, and their intersection is null. This proves the projection assertion.

For a strict example choose a closed nowhere dense subset $K$ of an interval with positive Gaussian measure $\nu(K)>0$, for instance by removing a dense union of open intervals of sufficiently small total length. The event $H\in K$ is closed, nowhere dense and of positive mass. It has no representative with null boundary. Such a representative would contain a nonempty open set modulo null sets, impossible by the open dense complement and full support. Its projection lies in $Z(E_D)$ and does not commute with all cut-preserving endomorphisms. This proves (2).

## 4. Local constancy and continuity of maps

If $T\in Z(E_{\rm cut})$, its coefficient function $f:X\to B$ is locally constant on an open set of full measure after changing it on a null set. To see this, write $G_f=\bigcap_j P_j$ as a decreasing intersection of finite constructions. Off a common null set the local ranks tend to one and $G_{f(x)}\subseteq P_j(x)$ for every $j$. For each fixed $j$ and $c\in B$, the function
$$
          d_{j,c}(x)=r_x(P_j+G_c)-r_x(P_j)
$$
is continuous off the finitely many total boundaries of $P_j$ by the same local estimate. At a good point $x$ pick $j$ with $r_x(P_j)<2$, avoiding these boundaries, and put $c=f(x)$. Here $d_{j,c}=0$. In a neighborhood it stays strictly below $2-r_y(P_j)$ at the varying point $y$. At a good point $y$ of that neighborhood with $f(y)\ne c$, the two distinct coefficient lines span the whole two-coordinate space, forcing equality instead. Thus $f=c$ almost everywhere on that neighborhood. Take a countable subcover of the resulting open union. Overlapping neighborhoods agree by full support.

Conversely **every** rational-valued function locally constant on a conull open set lies in $Z(E_{\rm cut})$. Cover the open set by countably many open boxes on which the value is constant. Each box is a central projection of the second row by the null-boundary result. On each box impose the corresponding rational graph equation by its projection. These equations are preserved by $E_{\rm cut}$ because it commutes with the projections. They determine the graph everywhere by literal meets. The same argument works for locally constant functions whose constant graphs are already in $A_\cap$.

There is a complementary continuity criterion, valid also for maps between complete realizations. A rational map carrying corresponding cuts into one another preserves all completed labels if and only if it is continuous for the least-support metrics. In one direction a map respecting all labels is a contraction. In the other take finite $P_j\to P$ in rank. A tuple in $P$ is approximated by tuples in $P\cap P_j$ using complements there. Their images in $P_j$ have distance tending to zero from $P$, by the same complement bound in the target. Continuity and closedness prove the claim. Equivalently, among maps preserving the raw cuts, continuity in the old metric automatically implies the contractive estimate.
