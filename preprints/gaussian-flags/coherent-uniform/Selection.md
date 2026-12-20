# A deterministic table of rational-subspace ranks

The construction uses countably many formal expressions. It produces convergent rational approximants. [External mathematics](Consistency.md) ensures that it never runs out of candidates. It never queries ranks from the external object.

## 1. Variables and tests

Index bits by natural numbers. A label is a translate of a positive half partition or a negative pairing from [Section 1](Construction.md#1-what-we-read-from-the-table), keeping the sign. Compare the actual partitions on a finite common support, using ignored spectators for a half partition and retained ones for a pairing. A label is supported on any finite block on which it has such a presentation.

Take cut symbols at rational thresholds. Form finite terms of arity $a$ from zero and whole spaces, cuts, sums, intersections, images and inverse images under rational matrices. Products and boxes abbreviate terms using projections. Give each term $A$ a number $r(A)\in[0,a]$.

1. Set zero and whole ranks to $0,a$. Impose monotonicity under every universally valid inclusion, modularity $r(A+B)+r(A\cap B)=r(A)+r(B)$ and the matrix formula
   $$
   r(tA+B)-r(B)=r(A)-r(A\cap t^{-1}B).
   $$
2. Require invariance under simultaneous relabeling. For terms supported on disjoint blocks impose $r(A\boxtimes B)=r(A)r(B)$. The box uses only column and row memberships in a common matrix of variables.
3. For $b\ge a$ impose $r(U^b\cap U^a)=r(U^b)$. Both signs have standard normal upper tails. On one bit the intersection of the positive cut at $a$ and the negative at $b$ has rank $\Pr(a\le Z\le-b)$. Relabel these tests together.
4. Impose primitive replication and the two three-bit median tests of [the construction](Construction.md#1-what-we-read-from-the-table) by the finite inequalities below.

**Universal inclusion is decidable.** Interpret repeated symbols identically but otherwise allow arbitrary subspaces. Present a term by variables in the ambient space, rational equations, unary symbol memberships and a linear output. Use extra variables for images, equal outputs for intersection and addition of outputs for sums. To test $A\subseteq B$ take a basis symbol per variable of $A$ modulo the equation rows. For each cut use the span of the marked forms in that quotient. Test membership of the universal output in $B$ by rational elimination. Any solution of $A$ in any assignment induces a linear map from this marked space respecting the marks. Thus the test suffices. The marked quotient itself proves necessity.

## 2. Finite inequalities for sums

For a normalized sum of $q$ independent signed copies and threshold $a$, take the sum of the intersections of cuts with grid thresholds $b_i\in[-m,m]\cap m^{-1}\mathbb Z$ satisfying $\sum b_i\ge a\sqrt q$. Denote it by $G_m$. This also covers the three-bit median since scaling does not change a zero cut. These finite expressions undercount the ideal sum cut by rank at most
$$
                  e(q,m)=q/m^2+q/m .
$$
Outside the event that some absolute coordinate exceeds $m$, round each coordinate down. At most $\sqrt q/m$ in normalized score is lost. Chebyshev and a normal density bound of one give the estimate. All masses here are computed inside one independent grid.

For each replication test on a term require the rank difference after substitution of those grids to have absolute value at most the sum of the $e(q,m)$ over all primitive occurrences. Count repetitions. For each gate test require the intersection of the two grids to be within $2e(3,m)$ of $1/2$. Require these for all positive $m$. Each lattice operation is nonexpanding in one argument in rank distance, so taking limits gives precisely the requested identities.

## 3. A specified infinite table

All tests are rational polynomial weak inequalities or equalities with computable constants. Enclose each prescribed normal probability by every interval in a fixed converging sequence of rational bounds. For example truncate outside $[-j,j]$ at cost $1/j^2$ and integrate on a rational mesh of width at most $j^{-3}$ using the density derivative bound one and rational enclosures of density values of error at most $j^{-4}$. No probability on two incomparable inputs occurs.

Fix effective orderings once. For example encode terms by trees of natural numbers with operation tags in the order zero, whole, cut, sum, intersection, image, inverse image. Use arity then arguments, reduced rational pairs with integers in order $0,1,-1,\ldots$, matrices in row order with dimensions first, labels by sign, increasing support list and partition as a list of least representatives in binary word order. Identify repeated descriptions of the same cut. Use shortlex of the flattened tree with child counts, using unary numbers terminated by a zero. The result may depend on the term ordering.

Interleave binary digits for $r(A)/\max(1,a)$ in increasing order of the sum of the zero-based term and digit indices, then by term. Each word gives closed dyadic boxes, retaining both expansions at shared endpoints. At level $n$ discard boxes refuted by interval evaluation of any of the first $n$ inequalities in an effective enumeration. Always discard descendants of discarded boxes. Unseen variables use the full interval. Interval arithmetic uses rational endpoints and converges on shrinking boxes for each fixed polynomial.

Choose the least surviving word at each level and use its left endpoints as rational approximants. The [consistency proof](Consistency.md) supplies a survivor at every level. For any fixed $k$ the first $k$ digits of these words are nondecreasing in lexicographic order and eventually constant. The limits fit together and survive every test. A false inequality at the limit would be refuted on a finite prefix. Hence the ordinary limits give one exact table. In particular every disjoint box equation holds exactly regardless of which ranks converge slowly.

[Lean proves survival, compatibility and minimality](lean/TetraStereo/Combinatorics/RankBranch.lean) for each such tree with a feasible node at every level. There is no claimed computable modulus of stabilization. A surviving finite word need not extend to a model.

## 4. Actual rational subspaces

Write $\delta(A,B)=r(A)-r(A\cap B)$ and $d=\delta+\delta^{\rm op}$. Modularity and monotonicity give the triangle inequality by intersecting inside the middle space. For nested inputs the rank increment of sum or intersection with a fixed term is at most the original increment, by modularity. For images the same holds by the matrix formula with $B=0$, and for inverse images by applying it to the whole domain. Compare arbitrary inputs through their intersection. Thus all operations descend to the zero-distance quotient and extend to its metric completion. Universal identities, including projection formulas for linear systems, survive by continuity. Order is detected by $\delta=0$. Monotone sequences are Cauchy because their ranks are bounded and monotone. This gives (D1)–(D5).

Realize these completed types in one rational space by the [tuple construction](../threshold/Extension.md#3-a-rank-limit-represented-by-actual-vector-spaces).

* Start with a distinct tuple of symbols for each type. Assign products across independent tuples and project to sublists. The type of a list of rational combinations is the corresponding matrix image of a joint type.
* For every old tuple $b$ with type contained in $tU$ introduce a new tuple $y$ with membership in $U$ and $ty=b$. Define the joint type by intersection with these constraints. Its old projection is exactly the old type by the universal projection identity. For finitely many requests use separate witnesses even when they refer to the same old variables. Projecting out a whole witness leaves the rest unchanged. Use projections for sublists. Repeat for countably many rounds.
* Divide the free rational space by the combinations of zero type. The joint type of two such combinations lies in the zero product, so these form a subspace. Adding a zero-type vector does not change a tuple's type. Realize $U$ by tuples with type contained in $U$. Linear closure follows by products and addition. Intersections and inverse images hold directly, images by witnesses and sums by addition. Each original tuple tests its own inclusion, giving faithfulness.

The action required on distinguished lattices is induced by renaming. Recover real primitive cuts by increasing rational thresholds tending to the desired threshold. The atomless marginal makes these Cauchy and gives left continuity.
