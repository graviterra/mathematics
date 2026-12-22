# How many primitive tests does a convex geometry need?

**Graviterra** · Independent composition

[Classification](THEOREM.md) · [Topology of the tests](DUALITY.md) · [One possible dependent point](ONE-ROOT.md) · [Two tests in general](DEEP-TWO-SCORES.md)

Allowing every test separately gives the classical convex dimension. Allowing tests to be mixed across slots gives a different invariant. It has an exact geometric interpretation using a simplex with one fixed face.

## 1. Two resources

Let $C$ be a convex geometry on a nonempty finite set $X$ of $n$ distinguishable alternatives. Choose $d\ge1$ primitive tests, each costing one copy. Give $x$ a column of scores $f(x)\in\mathbb R^d$. We can run a word, specified by a nonzero vector $c\in\mathbb Z_{\ge0}^d$, on independent copies of the same $x$. Its cost is $|c|=\sum_j c_j$. For a family $A$ we observe
$$
 H_A(c)=\max_{a\in A} c\cdot f(a).
$$
Write $C_N^f(A)$ for the set of candidates that cannot strictly beat $A$ on any word of cost at most $N$. Let $C_\infty^f$ use all words. The empty family is distinguished. Define
$$
 p_N(C)=\min\{d:\exists f,\ C_N^f=C_\infty^f=C\},
 \qquad 1\le N\le\infty .
$$
There are **no other tests** in this optimization. Requiring the full closure too prevents a design from passing a short experiment and then contradicting the prescribed dependencies later. The index $N$ is a budget, not a required first time.

The minima exist by the [finite representation theorem](THEOREM.md#2-the-finite-classification). They decrease weakly to $p_\infty$ and reach it at a finite index. Indeed any fixed successful representation has just finitely many nonmemberships $(A,x)$ to witness. We optimize the experiment here. [Copy bounds](BOUNDS.md) studies a different problem where the numerical family is fixed and the rival profiles may be arbitrary.

For $A\ne\varnothing$,
$$
 x\in C_\infty^f(A)
 \quad\Longleftrightarrow\quad
 f(x)\in\operatorname{conv} f(A)-\mathbb R_{\ge0}^d. \tag{1}
$$
A convex combination dominating $f(x)$ works against all words. In the other direction, strict separation from this closed convex set has a nonnegative normal because the set contains all downward translates. A strict gap on a finite family persists at a nearby positive rational normal. Clear denominators. We use (1) throughout.

## 2. No advantage from irrational scores or impossible outcomes

**Robust realization theorem.** Fix $d$ and $N$, possibly infinite. If the budget can be met with scores in $\mathbb R\cup\{-\infty\}$, it can be met with nonnegative integer scores using the same $d$ primitive tests. The successful finite-valued matrices include an open set. We can arrange that each primitive strictly orders the alternatives and each nontrivial dependency admits a convex combination strictly dominating the dependent point in every coordinate.

For impossible outcomes take $0(-\infty)=0$ and count a family as nonempty even when all scores vanish in multiplicative units. For each nonmembership select one strict winning word meeting the budget. When $N=\infty$ only finitely many such words are still needed.

**Removing impossibilities.** Replace every $-\infty$ by a common $-M$ below all finite entries. The chosen strict words persist for large $M$. To see that dependencies persist, take a hidden $x\notin A$ and let $J$ be its finite coordinates. If $J$ is empty there is nothing to check. Otherwise retain opponents $A'$ finite on all of $J$. Using every coordinate in $J$ once shows $A'$ is nonempty. On $J$ these opponents must hide $x$. A separating word there could be repeated often enough and followed by one copy of every coordinate of $J$, defeating even the excluded opponents. By (1) a single probability vector on $A'$ dominates $x$ on $J$. On the remaining coordinates the replacement value at $x$ is minimal.

**Making the inequalities strict.** For each nontrivial dependency choose a minimal supporting subset and one dominating probability vector there. Every coefficient is positive by minimality. Take an ordering $r$ of $X$ whose prefixes are closed, obtained by successively deleting an extreme point. For every chosen support of $x$, at least one member has larger rank than $x$, since otherwise a prefix excluding $x$ would generate it. Hence, for one sufficiently large $B$ and $g(x)=B^{r(x)}$, all the chosen probabilities satisfy
$$
 g(x)<\sum_a \lambda_a g(a).
$$
Replace $f(x)$ by $f(x)+\epsilon g(x)\mathbf1$. The same probabilities now give strict domination. Choose $\epsilon>0$ small enough to keep all selected wins and avoid the finitely many primitive ties. These finitely many strict inequalities persist on an open neighborhood.

Approximate in that neighborhood by rationals, translate each primitive by a constant to make it nonnegative, and clear a common denominator. The strict words and every required dependency persist. This construction may shorten other first winning times. It proves equality of the attainable budgets. ∎

In particular, if a design is required to have the **minimum** cutoff among $d$-probe realizations, an integral design achieves that minimum as well.

## 3. The simplex characterization

Let $S=\operatorname{conv}(0,e_1,\ldots,e_d)$ and let $Q=\operatorname{conv}(e_1,\ldots,e_d)$ be the face opposite the origin.

**Theorem.** $p_\infty(C)\le d$ if and only if there are labelled points $y_x$ in the **interior** of $S$ such that for every subset $A$
$$
 x\in C(A)
 \quad\Longleftrightarrow\quad
 y_x\in\operatorname{conv}\big(Q\cup\{y_a:a\in A\}\big). \tag{2}
$$
Thus the minimum probe count is the least dimension for this particular form of generalized convex shelling. The fixed set is an entire simplex facet, with all labels on one side. Allowing an arbitrary auxiliary polytope gives a broader representation problem. See [Richter and Rogers on generalized convex shellings](https://arxiv.org/pdf/1502.01941#page=3).

**Proof.** Pad with duplicate tests if needed. Translate each score coordinate so that every $f_j(x)<0$ and set
$$
 y_x=\frac{-f(x)}{1-\sum_j f_j(x)},\qquad
 h_x=1-\sum_j(y_x)_j>0.
$$
This is a bijection from the open negative orthant onto the open simplex, with inverse $f(x)=-y_x/h_x$.

A convex expression $y_x=\sum_a t_a y_a+\sum_j b_j e_j$ gives $h_x=\sum_a t_a h_a$. Dividing by $h_x$ gives
$$
 f(x)=\sum_a\frac{t_a h_a}{h_x}f(a)-\frac{b}{h_x}.
$$
Conversely, given $f(x)=\sum_a\lambda_a f(a)-v$ with $\lambda$ a probability and $v\ge0$, use $t_a=\lambda_a h_x/h_a$ and $b=h_xv$. The resulting expression has total mass one, by summing its coordinates and adding the heights. Apply (1). For $A=\varnothing$ no interior point belongs to $Q$. ∎

The copy budget also has a geometric meaning in these coordinates. A normal $c$ ranks the labels by $-c\cdot y_x/h_x$. Only its ray matters. Up to budget $N$, we can use exactly the nonnegative rational directions whose primitive integer representative has coordinate sum at most $N$.

## 4. What happens at one copy?

A **copoint at $x$** is a maximal closed set omitting $x$. Every closed set is the intersection of copoints containing it, by enlarging it as far as possible while omitting each point outside it. Let $w(C)$ be the largest antichain in the poset of copoints ordered by inclusion. Write
$$
 R_d(N)=\#\{c\in\mathbb Z_{\ge0}^d:1\le |c|\le N,\ \gcd(c_1,\ldots,c_d)=1\}.
$$

**Theorem.** For positive finite $N$,
$$
 p_1(C)=w(C)=\operatorname{cdim}(C),\qquad
 d\ge p_N(C)\ \Longrightarrow\ R_d(N)\ge w(C). \tag{3}
$$
Here $\operatorname{cdim}$ is the classical [convex dimension defined by chains of copoints](https://arxiv.org/pdf/1109.2561#page=1).

Indeed each available direction gives a chain of closed sets by taking all lower score cuts. Every copoint $F$ at $x$ is such a cut for at least one word within budget. A word strictly beating $F$ at $x$ has a strict lower cut containing $F$ and missing $x$, so maximality makes the cut equal to $F$. Each direction can therefore account for at most one member of any antichain.

Conversely cover the copoints with $w(C)$ chains by Dilworth's theorem. Enlarge each to a maximal chain of closed sets, which lists all points one at a time by anti-exchange. Assign one primitive score $M^{r_j(x)}$ to the order of each chain, with $M>n$. Whenever $x\notin C(A)$, some copoint in these chains contains $A$ and misses $x$, giving a primitive win. For $x\in C(A)\setminus A$, every order ranks some $a\in A$ above $x$. Thus $M^{r_j(x)}$ is below the average over $A$ in each coordinate. This persists under all additions, proving (3).

The capacity bound is sharp for the identity closure on $n$ points. Each must win uniquely against the other $n-1$. Given $n$ distinct available directions, normalize them to probabilities $u_i$ and use
$$
 f(i)=2u_i-\|u_i\|^2\mathbf1.
$$
At a frequency $u$ the score is $\|u\|^2-\|u-u_i\|^2$, so frequency $u_i$ singles out $i$. For $d=2$ the capacity is $R_2(N)=1+\sum_{j=1}^N\varphi(j)$, counting both ends of the unit interval and all reduced fractions in between. Here $\varphi(1)=1$.

Counting directions can be very far from sufficient. [Two primitive tests](DEEP-TWO-SCORES.md) gives geometries realizable with $d=2$ whose best cutoff is doubly exponential in the number of labels, whereas $w(C)\le2^n$. [One dependent point](ONE-ROOT.md) identifies a substantial class where counting is sufficient.

## 5. When only singleton dependencies matter

Let $P$ be a nonempty finite poset, and $C(A)=\downarrow A$. Write $\dim P$ for the [Dushnik–Miller dimension](https://arxiv.org/pdf/1109.2561#page=1), the minimum number of linear extensions whose intersection is the given order, using one for a chain. Then
$$
 \boxed{p_1(\downarrow)=\operatorname{width}(P),\qquad
 p_\infty(\downarrow)=\dim P.}
$$
The dimension on the right is that of the order on the alternatives themselves.

Indeed the copoint at $x$ is $X\setminus\uparrow x$. Their order by inclusion is $P$, giving the first equality. Singleton comparisons in (1) require an embedding of $P$ in the coordinatewise order on $\mathbb R^d$. Break ties in each coordinate by one common linear extension. Every comparison in $P$ persists, and every incomparable pair has strict comparisons in both directions. Thus $\dim P\le d$.

For the reverse inequality take a realizer with $d$ orders of ranks $r_j=0,\ldots,n-1$. Put
$$
 f_j(x)=-M^{-r_j(x)},\qquad M>d\text{ an integer}.
$$
All words preserve the order. For each $x$ take the single word $c_j=M^{r_j(x)}$. It gives $x$ score $-d$. If $a\not\ge x$, at least one rank of $a$ is smaller and that term gives at most $-M$, so the word defeats every such $a$ at once. This proves the second equality and gives cutoff at most $dM^{n-1}$ for this choice. ∎

For an antichain with $n\ge2$ the change is from $n$ primitive probes to two. For a chain it stays at one. For subspaces on a fixed finite catalogue this counts the additive experiments capable of reproducing the containment closure. It makes no assumption that arbitrary chosen scores are individual tensor evaluations on those subspaces.

## 6. Exact certificates for a proposed budget

For each nontrivial membership $x\in C(A)\setminus A$ retain the inclusion-minimal premises $A$. These pairs $(A,x)$ are the rooted circuits. For a proposed design choose the following data.

* For each rooted circuit choose a positive probability $\lambda^{A,x}$ on $A$.
* For each copoint $F$ at $x$ choose a nonzero count vector $c^{F,x}$ of cost at most $N$.
* Choose a real score matrix with rows $g_1,\ldots,g_d$ on $X$.

The exact feasibility criterion is
$$
\begin{aligned}
 g_j(x)&<\sum_{a\in A}\lambda_a^{A,x}g_j(a)
       &&\text{for every rooted circuit and every }j,\\
 \sum_j c_j^{F,x}\big(g_j(x)-g_j(a)\big)&>0
       &&\text{for every copoint and every }a\in F.
\end{aligned} \tag{4}
$$
For $N=\infty$ the counts may instead be nonnegative real numbers of sum one. Strictness permits rational approximation. Necessity follows from Section 2. Sufficiency follows by enlarging every nonmembership to a copoint and shrinking every nontrivial membership to a rooted circuit. In particular an average certificate uses the **same** probabilities across all probes, and a separating certificate uses the **same** word against all members of a copoint.

This gives a finite semialgebraic question using only strict inequalities and probability normalizations, with a finite list of possible words for finite $N$. It also gives a practical test for an explicit design. For an already fixed matrix, replace the first strict inequality by weak domination, since the strict version uses the freedom to redesign. One can then check the two rows separately by convex feasibility and by enumerating directions through the proposed budget.

## 7. A universal size bound with a fixed number of probes

For each fixed $d$, if $p_\infty(C)\le d$, then there is a $d$-test realization with **both** the integer score magnitudes and the cutoff at most
$$
 2^{\,2^{O_d(n)}}.
$$
Here the implicit constant may depend on $d$. This order of growth of the cutoff is necessary in the worst case for [two probes](DEEP-TWO-SCORES.md#6-the-optimal-worst-case-cutoff) and [each fixed larger number](DEEP-HIGHER-SCORES.md).

**Proof.** For each $x$ assemble all rows $f(x)-f(a)$ for $a\ne x$ and all coordinate rows $e_j$. To win over $A$ one needs a vector with positive pairing against the rows indexed by $A$ and the coordinate rows. A strict winner can be perturbed to have all coordinates positive. Such a vector exists exactly when zero is outside the convex hull of the selected rows. The signs of their square minors decide this. A nonnegative dependence of minimal support has nullity one on its support, for otherwise a second dependence lets us move to the first vanishing coefficient. Its signs are given by cofactors after selecting independent columns, with a zero row treated separately.

For fixed $d$ the signs are therefore those of $O_d(n^{d+1})$ polynomials of degree at most $d$ in $dn$ variables, with integer coefficients bounded in terms of $d$. Section 2 gives an open realization region. Choose a point there avoiding the zeros of every minor polynomial that is not identically zero. Retain its strict signs. All matrices with those signs give the same closure. The minors are each homogeneous, since the identity rows are constant and the other rows are linear. Rescale the chosen solution into the unit box.

For explicit control of the size, introduce one slack $0\le u\le1$ and require every prescribed signed polynomial to be at least $u$ in that box. The maximum of $u$ is positive. Apply [Jeronimo, Perrucci and Tsigaridas, Theorem 1](https://arxiv.org/pdf/1112.0544#page=2) to the minimum of $-u$ on the compact connected component containing a maximizer. The number of variables is $dn+1$, the degree can be bounded by a fixed even integer at least two, and the constraint count is polynomial in $n$ for fixed $d$. Their bound gives $u_{\max}\ge2^{-2^{O_d(n)}}$. The derivatives of each minor on the box are bounded in terms of $d$. Rounding to a grid with common denominator $2^{2^{O_d(n)}}$ therefore preserves all signs. Clear denominators and translate.

For each winning problem replace the strict inequalities by lower bounds one after rescaling. A vertex exists by minimizing the coordinate sum in the positive orthant. Solve its $d$ independent tight inequalities as equalities and multiply by the absolute determinant. The resulting positive integer vector has size polynomial in the integer score bound for fixed $d$, by the determinant expansion. This gives the stated copy bound simultaneously for all comparisons. ∎

This argument gives an upper bound after redesign. It does not bound the delay of a *given* real score matrix by its dimensions. [A four-point example](GEOMETRY-COST.md#four-labels-and-the-exact-sequence-of-costs) shows why.
