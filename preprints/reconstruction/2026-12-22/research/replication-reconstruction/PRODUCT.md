# The closure operation induced by combining slots

**Graviterra** · Independent composition

[Finite classification](THEOREM.md) · [Lean proofs and replay](lean/README.md) · [Choosing numerical probes](PROBES.md) · [A failure of early stabilization](PLATEAU.md) · [Endpoint criterion](TRANSITIONS.md) · [Cycle obstruction](COVER-OBSTRUCTIONS.md) · [Histories](HISTORIES.md)

There is a sharp statement one can make **from the one-copy closure alone**. It gives the fastest possible separation of each candidate on every reference family. A single experiment attains all these speeds at once. It also refines the tensor-power argument that started this question.

The [prior work audit](PRIORITY.md#4-earlier-results-specific-to-independent-composition) compares this operation at a single root with the [secant complexes of Sturmfels and Sullivant](https://arxiv.org/pdf/math/0506223#page=7), including [their coloring result](https://arxiv.org/pdf/math/0506223#page=10). The simultaneous realization across all roots and word lengths is the additional question.

## 1. The product

Let $C_i$ be closure operators on one set $X$, with $C_i(\varnothing)=\varnothing$. The index $i$ identifies a slot. Define $P((C_i)_{i\in I})$ by the escape rule
$$
 \boxed{
 x\notin P((C_i))(A)
 \quad\Longleftrightarrow\quad
 A\subseteq\bigcup_{i\in I} A_i
 \ \text{for some }(A_i)\text{ with }x\notin C_i(A_i)\text{ for every }i.
 } \tag{1}
$$
One may restrict to pieces inside $A$ or enlarge each piece to its closure. For two slots write $C\star D$. For $N$ identical slots write $P_N(C)$.

Equivalently, take all unions of one closed set from each slot, then close this family under intersections. The result is exactly the family of closed sets of $P$. Indeed (1) says that $x$ escapes precisely when one such union covers $A$ and omits $x$. This proves the closure laws. With two slots the formula is
$$
 (C\star D)(A)=
 \bigcap_{A\subseteq B\cup F}\big(C(B)\cup D(F)\big).
$$

**Slot calculus.** The product is symmetric and associative. Grouping slots gives
$$
 P_1(C)=C,\qquad P_m(C)\star P_n(C)=P_{m+n}(C),\qquad
 P_m(P_n(C))=P_{mn}(C).
$$
To see associativity, a cover by pieces each of which itself admits a cover can be flattened to one cover. Conversely group the pieces in any desired way. This works for different closures in different slots. The identity for $\star$ is the closure sending every nonempty set to $X$. The product is monotone in each argument under pointwise inclusion and distributes over nonempty pointwise intersections of closures. For the latter, escaping an intersection means escaping at least one factor. Empty pieces show that $C\star D\le C,D$.

**Anti-exchange is inherited from any one slot.** Suppose $C_i$ satisfies anti-exchange for some $i$. Let $x$ escape $A$ in the product, witnessed by pieces $A_j$. Suppose $x$ no longer escapes after adding $y$. Assigning $y$ to slot $j$ would give a cover unless
$$
 x\in C_j(A_j\cup\{y\})
 \quad\text{for every }j .
$$
Since $x\notin C_j(A_j)$, idempotence forces $y\notin C_j(A_j)$ for every $j$. If $y$ also ceases to escape on adding $x$, the same argument gives $y\in C_j(A_j\cup\{x\})$ for every $j$. Applying anti-exchange in slot $i$ gives $x=y$. ∎

In particular $P_N$ carries convex geometries to convex geometries. Thus the product itself has least generators on finite ground sets as soon as one factor has them.

## 2. The fastest possible separation

Take a finite catalogue. In each slot $i$ we may choose one of its available tests. Individual scores are real, the score of the tuple is the **sum** of slot scores on the same label, and the observation is the maximum over the family. Denote the individual closures by $C_i$ and the tuple closure by $D$.

**Theorem.**
$$
 \boxed{\displaystyle P((C_i))\ \le\ D .} \tag{2}
$$
This lower bound on the hidden set is sharp simultaneously for every family, candidate, and grouping of slots.

**Necessity.** If a tuple exposes $x$ over $A$, then for each $a\in A$ at least one summand of $x$ exceeds the corresponding summand of $a$. Group the defeated rivals by slot. The $i$-th test beats the entire $i$-th piece, proving (1). The same argument covers additive scores with $-\infty$ allowed, since a strict win over a nonempty family has finite total score at $x$.

**Attainment.** Give slot $i$ one binary test for every $C_i$-closed set $F$,
$$
 b_F(x)=\mathbf1_{\{x\notin F\}} .
$$
Its one-slot closure is $C_i$. In (1) close each piece and run its test. The candidate scores one in every slot and every opponent loses at least one unit. This suffices. ∎

For a single collection of primitive scores repeated on $N$ copies write $C_N$ for the closure using all words through length $N$. We have
$$
 P_N(C_1)\le C_N\le C_1,\qquad
 C_m\star C_n\le C_{m+n},\qquad P_m(C_n)\le C_{mn}.
 \tag{3}
$$
For the last two inequalities split a successful word into consecutive blocks of the indicated maximum sizes. An empty block is harmless. These are bounds for **words made from the original probes**. Allowing new indivisible tests of higher cost can violate them.

For the binary construction equality holds at every budget in (3). Conversely if $C_1$ is a convex geometry, the [rank construction](THEOREM.md#constructing-the-experiment-from-the-closure) makes the *other* endpoint $C_N=C_1$ hold for all $N$. Thus even full knowledge of the one-copy closure may leave both extremes possible.

**Fixed points.** $P_2(C)=C$ exactly when the closed sets are closed under finite unions. Indeed every union of two closed sets is closed for $P_2(C)$, and conversely the intersection description applies. These are precisely the topological closures. The decreasing intersection over all finite powers has as closed sets the arbitrary intersections of finite unions of $C$-closed sets. It is the greatest topological closure below $C$. To check this directly, $x$ escapes the intersection exactly when a finite union of closed sets separates it. The family of intersections is closed under finite unions by distributivity.

On a finite universe, already
$$
 P_{|X|}(C)(A)=\bigcup_{a\in A} C(\{a\})
$$
for $X\ne\varnothing$, by the cover by singletons. On a particular nonempty input, $|A|$ slots suffice. A finite topological closure is a down-set closure under the specialization preorder $x\preceq y$ iff $x\in C(\{y\})$. For convex geometries this preorder is a partial order by anti-exchange. The least generator has reduced to the maximal antichain.

## 3. First detection is a coloring problem

On a finite catalogue fix $x$ and consider the hypergraph on the rival labels. Its edges are the inclusion-minimal sets $S$ with $x\in C(S)$. For a nonempty reference family $A$ let $\kappa_x(A)$ be the least number of colors needed on $A$ so no edge contained in $A$ is monochromatic. Use infinity if an edge is a singleton. Then
$$
 x\notin P_N(C)(A)\quad\Longleftrightarrow\quad \kappa_x(A)\le N.
$$
The color classes are exactly the pieces in (1), since by finiteness a set avoids generating $x$ precisely when it contains no edge. A cover can be made into a partition by assigning each rival to one piece that contains it.

Thus $\kappa_x(A)$ is the **earliest possible separation time** over all primitive score tables with one-copy closure $C$. The canonical indicator table attains every one of these numbers. For $C$ a convex geometry, the unique irredundant generator of the closure of $A$ under $P_N(C)$ consists exactly of
$$
 \left\{x\in A:\ \kappa_x(A\setminus\{x\})\le N\right\},
$$
using zero for the empty rival family. Indeed these are the members that cannot be removed without loss. Anti-exchange guarantees that all of them together suffice.

In particular the powers need not stop at two. If a root is generated by every pair among $m$ leaves and by no singleton, the relevant graph is complete. Each additional slot permits one further leaf to be beaten. The full set of leaves hides the root under the fastest experiment through degree $m-1$.

### A precise interpolation theorem with one possible dependent point

Let $C$ and $D$ be [one-root geometries](ONE-ROOT.md) on the same finite set with the same root $z$, all other points free, and all singletons closed. For a specified $N\ge1$ there exists a single collection of real additive probes such that
$$
 C_1=C,\qquad C_N=C_\infty=D
$$
if and only if
$$
 \boxed{\displaystyle P_N(C)\le D\le C.} \tag{4}
$$
Even more, one can attain
$$
 C_j(A)=D(A)\cup P_j(C)(A)\qquad(j\ge1). \tag{5}
$$
The union here is pointwise on each input. In general a pointwise union of two closures need not be idempotent. In this statement only the root can be added.

To prove it, write $\Delta_C\subseteq\Delta_D$ for the two avoidance complexes. Use zero root score. For every face $U$ of $\Delta_D$ and face $F$ of $\Delta_C$ give a primitive score $-1$ on $U\cap F$, zero on $U\setminus F$ and $|X|$ outside $U$. Also give each leaf its own test of score one on that leaf and zero elsewhere, ensuring it is always free.

In one slot the root can beat exactly the faces of $\Delta_C$. Every nonface of $\Delta_D$ contains a leaf outside each $U$, so the sum of the scores over that nonface is nonnegative on every probe. Its uniform average dominates the root and prevents a win at any cost. Finally if a face $U$ of $\Delta_D$ can be covered by $j$ faces of $\Delta_C$, keep this $U$ fixed and run the tests for those covering faces. Every leaf of $U$ receives strictly negative total. This proves (5) by necessity in (3), and then (4). ∎

## 4. What the product says about the original tensor theorem

Take a finite list of rival subspaces $A_1,\ldots,A_m$ and a nonzero candidate subspace $Z$ of a vector space over any field. Let the one-copy closure be span containment on this catalogue. Ignore the zero subspace or record it as a fixed bottom. A set of rivals avoids $Z$ precisely when a linear functional vanishes on their span but is nonzero on $Z$.

A **product of $N$ linear functionals** separates $Z^{\otimes N}$ from $\sum_i A_i^{\otimes N}$ exactly when the rivals can be covered by $N$ subfamilies each of whose spans misses containing $Z$. Indeed the product is nonzero on $Z^{\otimes N}$ exactly when each factor is nonzero on $Z$. It annihilates $A_i^{\otimes N}$ exactly when some factor vanishes on $A_i$. So the exact product-test cost is the chromatic number of the hypergraph of minimal subfamilies whose span contains $Z$. The original bound $m$ follows by giving each rival its own color when none contains $Z$.

**Allowing arbitrary multilinear functionals can improve this cost without bound.** Let $Z$ be a plane and the rivals $m\ge2$ distinct lines in it, over a field with enough lines. Any two lines span $Z$, so a product test needs $m$ copies. But the alternating determinant in degree two annihilates every $A_i^{\otimes2}$ and remains nonzero on $Z^{\otimes2}$. Degree one cannot distinguish $Z$ from the family. The unrestricted cost is therefore exactly two, valid also in characteristic two.

This is the difference between the closure operation forced by combining primitive tests and the extra information supplied by genuinely higher-degree observations. The original theorem is valid under both choices, with the product argument giving a universal upper bound.

## 5. Evidence and assumptions

The [Lean replay](lean/README.md) verifies the cover closure, flattening, anti-exchange inheritance, the lower bound for finite sums of real scores, the simultaneous binary construction and singleton saturation. The coloring language, the one-root interpolation argument, the infinite topological statement and the tensor interpretation are written proofs. The two meanings of binary experiments agree here on the optimal closure. Indicators added as real scores can attain the cover bound. Pass/fail conjunctions do so by the same pattern of simultaneous passes. Other aggregations and inaccessible mixtures of tests need their own treatment.
