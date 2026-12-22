# Which first and last closures can the same experiment realize?

**Graviterra** · Independent composition

[The product of slots](PRODUCT.md) · [An obstruction from directed cycles](COVER-OBSTRUCTIONS.md) · [One-root histories](HISTORIES.md) · [Probe counts](PROBES.md)

Let $C,D$ be convex geometries on a nonempty finite catalogue $X$, $|X|=n$. We seek one collection of real-valued primitive tests for which maximum observations of additive words give
$$
 C_1=C,\qquad C_\infty=D.
$$
If feasible, how soon can the transition be complete? Here we can redesign the numerical scores and use as many probes as needed. We prescribe the two endpoint closures. We do not prescribe the intermediate measurements or their numerical values.

**Results.**

* Any feasible transition can be made complete by $\max(1,n-1)$ copies. The bound is sharp.
* The optimum is the least number of compatible orders needed to rule out a common dominating mixture at every final copoint, optimized over a single system of probability certificates for the permanent dependencies. Formula (3) below is exact.
* Prescribing an arbitrary finite set of intermediate closures and the eventual closure is also decidable, even without a bound on the number of probes. Section 4 gives an explicit finite bound on the number needed for that decision.

These bounds allow extra primitive tests. Fixing the number of tests gives a [different optimization problem](PROBES.md#7-a-universal-size-bound-with-a-fixed-number-of-probes).

## 1. The possible primitive tests

Necessarily $D\le C$ pointwise. We assume this throughout. Every rooted circuit of $D$ consists of a point $x$ and an inclusion-minimal set $A$ of other points generating it in $D$. Assign each such pair a strictly positive probability vector $\lambda^{A,x}$ on $A$. We will optimize over this entire collection $\lambda$ simultaneously.

A total order $L$ is compatible with $C$ if each prefix is $C$-closed. Define the cone of permissible primitive scores for this order to be
$$
 K_L(\lambda)=\left\{g\in\mathbb R^X:
 \begin{array}{l}
 g\text{ is weakly increasing along }L,\\
 g(x)\le\sum_{a\in A}\lambda^{A,x}_a g(a)
 \quad\text{on every rooted circuit of }D
 \end{array}\right\}. \tag{1}
$$
Any test in any such cone preserves all dependencies of $C$ in one slot. For if $g(x)>\max_{a\in B}g(a)$, the strict lower cut below $g(x)$ is a closed prefix containing $B$ and omitting $x$. Moreover **all sums** of tests from these cones preserve $D$, since the same $\lambda$ works in every cone.

Conversely, every realization of the endpoints yields one such collection $\lambda$ and every primitive belongs to at least one cone. Indeed the sublevel sets of a primitive are $C$-closed, and that chain can be extended to a maximal chain of closed sets, hence to a compatible order. [Convex domination](PROBES.md#1-two-resources) gives the probabilities for the rooted circuits. For infinitely many primitives, each finite subcollection gives a nonempty closed set of dominating probabilities on the circuit simplex. These sets have the finite intersection property, so compactness gives one probability working on every primitive. A zero coefficient would give the same domination by a proper subset, contradicting minimality.

For any choice of $\lambda$ we can arrange all required one-copy separations with tests in the cones. For each copoint of $C$ choose a compatible order in which it is a prefix. Use $g(y)=M^{\operatorname{rank}_L(y)}$ for sufficiently large $M$. Since $D\le C$, each rooted circuit of $D$ has at least one premise later than its conclusion. Taking $M$ larger than every reciprocal of an assigned probability ensures (1). A copoint at $x$ means a maximal closed set omitting $x$.

## 2. Ruling out a rival mixture

Let $F\ne\varnothing$ be a copoint of $D$ at $x$. Write $\mathcal P(F)$ for its probability simplex. For each compatible order $L$ of $C$ set
$$
 U_L(F,x;\lambda)=
 \left\{p\in\mathcal P(F):
       g(x)\le\sum_{a\in F}p_a g(a)\quad\text{for all }g\in K_L(\lambda)
 \right\}. \tag{2}
$$
This is a closed convex set of mixtures. For fixed $\lambda$ it is a polytope, since (1) gives a polyhedral cone and (2) can be tested on its finitely many generating directions, including both signs of a basis for its lineality space.

**Lemma.** A collection of orders $J$ permits a strict win over $F$ at $x$ by summing one permissible score per order if and only if
$$
 \bigcap_{L\in J}U_L(F,x;\lambda)=\varnothing.
$$

A common mixture rules out a win by summation. Conversely, every constraint in (2) is closed on the compact simplex, so emptiness is already witnessed by **finitely many individual tests** $g_1,\ldots,g_s$ drawn from those cones. With these tests as coordinates, no probability on $F$ dominates $x$. By strict separation there are nonnegative coefficients $b_j$ with
$$
 \sum_j b_jg_j(x)>\max_{a\in F}\sum_j b_jg_j(a).
$$
Combine all the terms assigned to the same order into a single primitive. This is legal since $K_L(\lambda)$ is a convex cone. The resulting sum is an actual word with at most one slot per order. Zero tests can be used for any unused orders. ∎

## 3. Exact minimum and the sharp linear bound

Let $h_\lambda(F,x)$ be the smallest cardinality of a set of orders with empty intersection in the lemma, or infinity if no such set exists. Ignore empty copoints, which every test handles by the nonempty-family convention. Define the optimum to be infinity for an impossible transition. Then the exact answer is
$$
 \boxed{\displaystyle
 N(C,D)=\min_\lambda
 \max\!\left(\{1\}\cup
   \{h_\lambda(F,x): F\ne\varnothing\text{ a copoint of }D\text{ at }x\}\right).
 } \tag{3}
$$

**Proof.** In an actual experiment select $\lambda$ as in Section 1. A word beating a copoint can use at most as many orders as it has slots. The lemma gives the lower bound. Conversely for fixed $\lambda$ and each copoint choose the winning tests supplied by the lemma. Pool all these tests and the one-copy witnesses of Section 1. Every test obeys $C$ in one slot and the **same** permanent certificates for $D$. Hence no mixed word can violate $D$. The chosen witnesses suffice since every nonmembership extends to a copoint. The minimum in (3) is over a nonempty set of values in the positive integers together with infinity, so there is no issue of an unattained infimum. ∎

Whenever $h_\lambda(F,x)$ is finite, [Helly's theorem](https://www.comm.utoronto.ca/~frank/notes/caratheodory.pdf#page=4) on the $(|F|-1)$-dimensional probability simplex makes it at most $|F|$. Thus
$$
 N(C,D)<\infty\quad\Longrightarrow\quad N(C,D)\le\max(1,n-1).
$$
For sharpness take $n-1\ge2$ free leaves and a root generated by any two leaves in $C$, and let $D$ be the identity. A primitive cannot beat two leaves at once at the root. Exposing the root against every leaf therefore takes at least $n-1$ slots. The [binary construction](PRODUCT.md#2-the-fastest-possible-separation) meets the bound.

The link with [covering by one-copy pieces](PRODUCT.md#3-first-detection-is-a-coloring-problem) is explicit. When $D$ is the identity, (1) imposes only the order. A probability survives $L$ in (2) precisely when it is supported on the rivals ranked above $x$. The intersection first becomes empty when the lower prefixes of the chosen orders cover $F$. In the general case the mixtures that survive different orders must be considered together. [Directed cycles](COVER-OBSTRUCTIONS.md) give arbitrarily large minimal failures of the covering condition's sufficiency.

**Numerical scores.** One may always choose integer probes for a feasible pair at its optimal budget. In the construction for fixed $\lambda$, add one-copy order tests as in Section 1. Perturb each chosen primitive by a small positive multiple of the exponential test for its own order. This keeps every intended strict win, puts each row strictly inside its order inequalities, and makes every nontrivial domination strict. Approximate all rows by rationals in this open region, then clear denominators. The common probabilities stay valid. Translating each row permits nonnegative values.

## 4. A finite test for arbitrary prescribed checkpoints

Suppose we prescribe closures $C_j$ for finitely many positive budgets $j\in J$, and the terminal closure $D$, with no bound on how long it may take to reach $D$. All have empty set closed. The following argument allows even intermediate closures failing anti-exchange. If distinguishable labels are required, insist on distinct profiles, equivalently on no pair mutually generating one another from singleton sets in $D$.

For a closure $E$, write $\mathcal M(E)$ for the pairs $(F,x)$ where $F$ is a nonempty maximal closed set omitting $x$. If the history is possible, there is a realizing experiment using at most
$$
 \boxed{\displaystyle
 1+\sum_{j\in J} j\,|\mathcal M(C_j)|
    +\sum_{(F,x)\in\mathcal M(D)} |F|
 } \tag{4}
$$
primitive tests, **with their original scales preserved**.

For each specified copoint at budget $j$ retain the letters of one successful word of length at most $j$. For each final copoint retain at most $|F|$ original primitives as follows. A final winning word supplies finitely many individual mixture inequalities with empty intersection in $\mathcal P(F)$, since a common mixture would defeat that word. Keep a subcollection of size at most $|F|$ by Helly. The retained tests alone still permit some winning word by strict separation, rational approximation and repetition. We do not rescale these individual tests, since that could change early outcomes. Retain at least one test even if all lists are empty. Deleting tests cannot create new wins. Each prescribed nonmembership still has a witness, establishing (4). This proof also permits an initial family of infinitely many primitives.

Pad to (4) by duplicating tests. There are now finitely many score variables and finitely many words at the specified budgets. Compare scores directly for every family and candidate at every prescribed budget. Terminal memberships use convex domination with probability variables. Terminal nonmemberships use a strict separating nonnegative direction of sum one. These are finite Boolean combinations of polynomial inequalities and equalities with rational coefficients. [Decision over the reals](https://arxiv.org/pdf/2407.18006#page=21) therefore suffices. This is a finiteness result, with no polynomial-time claim. When specifying the entire history through its final change, include a budget at which the terminal closure is already required.

If some primitive entries are impossible, first retain witnesses for the checkpoints. On the finite catalogue also retain one actual winning word per terminal copoint. Replacing all impossible entries in this finite subexperiment by a common sufficiently low finite number preserves every terminal dependency by the argument of [Probe counts, Section 2](PROBES.md#2-no-advantage-from-irrational-scores-or-impossible-outcomes). For short words, a candidate with an impossible score could gain a win upon replacement if all rivals also had impossible scores on that word. Thus (4) and the decision procedure as stated concern finite real scores.

There is a direct extension of the decision procedure for impossible entries. Enumerate a feasibility mask for each label on the primitives. The restriction to finitely many letters still works with the following modification. For a final witness against $F$, take its support of letters $S$. Retain at most $|F|$ of these letters to eliminate, one by one, rivals having an impossible entry on $S$. The remaining rivals $F'$ are finite on $S$, as is the candidate. Use one elimination letter per eliminated rival and at most $|F'|$ further letters by Helly for those remaining. If $F'$ is empty no further letter is needed. Otherwise repeat a separating word on those further letters sufficiently often before appending the elimination letters. This keeps the total number of distinct primitives within (4). With masks fixed, every finite-budget comparison is explicit. For terminal comparisons at $x$, use all letters finite at $x$ and discard rivals impossible on any of them. An empty letter set cannot win over a nonempty family. An empty surviving rival set with some available letter admits a win. Otherwise use the same convex domination or separation tests on the remaining finite entries. This establishes decidability with either convention.
