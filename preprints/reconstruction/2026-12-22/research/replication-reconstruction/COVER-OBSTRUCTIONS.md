# An order obstruction to prescribing both the first and the final closure

**Graviterra** · Independent composition

[Primitive tests](PROBES.md) · [One-root geometries](ONE-ROOT.md)

The covering condition can fail to be sufficient even when **two pieces already suffice for every target against all its rivals**. In the family below, a directed graph gives an exact criterion. An acyclic graph permits the prescribed transition in two copies. A directed cycle prevents the transition at any depth, even with arbitrarily many primitive tests.

Write $C_N^f$ for the closure tested by all nonempty additive words through length $N$, and $C_\infty^f$ for the full closure. For a closure $C$, the condition $x\notin P_N(C)(A)$ means that $A$ can be covered by at most $N$ sets $S$ with $x\notin C(S)$.

## 1. The family

Take a finite directed graph with vertices $i$ and edges $i\to j$. Use labels $u,v$, one label $y_i$ per vertex, and one label $x_{ij}$ per edge. Define $D$ by the rules
$$
 \{u,v\}\longrightarrow y_i\qquad\text{for every }i.
$$
Define $C$ by adjoining to these rules
$$
 \{u,y_i\}\longrightarrow x_{ij},\qquad
 \{v,y_j\}\longrightarrow x_{ij}\qquad(i\to j).
 \tag{1}
$$
Take closure under the rules, so in particular $\{u,v\}$ generates every edge label in $C$. Both closures are convex geometries with all singletons closed. Every implication goes strictly upwards through the three levels of labels, which gives anti-exchange.

If there are no loops, $P_2(C)$ is the identity. To avoid $y_i$ split the other labels by separating $u$ from $v$. To avoid $x_{ij}$ put $u,y_j$ on one side and $v,y_i$ on the other, distributing all remaining rivals arbitrarily. Each side avoids $x_{ij}$ under $C$. The endpoints are free. With loops allowed, three pieces always suffice by separating $u,v,y_i$ for a loop at $i$.

**Theorem.** The following are equivalent.

1. Some additive word experiment satisfies $C_1^f=C$ and $C_\infty^f=D$.
2. Some such experiment also satisfies $C_2^f=D$.
3. The directed graph is acyclic.

## 2. A common mixing coefficient at each vertex

By [convex domination](PROBES.md#1-two-resources), the permanent implications of $D$ supply coefficients $\lambda_i\in[0,1]$ with
$$
 f(y_i)\le\lambda_i f(u)+(1-\lambda_i)f(v)
$$
on every primitive coordinate simultaneously. If the primitive values of $u,v$ on a coordinate are $a,b$, then (1) bounds the value of $x_{ij}$ there by
$$
 \begin{cases}
 \lambda_j a+(1-\lambda_j)b,&a\ge b,\\
 \lambda_i a+(1-\lambda_i)b,&a\le b.
 \end{cases} \tag{2}
$$
For instance when $a\ge b$, the primitive value is at most the larger of $b$ and the value of $y_j$. If $\lambda_j\le\lambda_i$, any $\lambda\in[\lambda_j,\lambda_i]$ therefore gives
$$
 f(x_{ij})\le\lambda f(u)+(1-\lambda)f(v)
$$
on every coordinate. This would put $x_{ij}$ in $C_\infty^f(\{u,v\})$, contrary to $D$. Thus **every edge forces $\lambda_i<\lambda_j$**. A directed cycle is impossible.

The argument permits infinitely many available primitives. On a finite catalogue one can retain just a witness for each first-degree nonmembership and all letters in one word for each final nonmembership. If impossible scores are allowed, the [common finite replacement](PROBES.md#2-no-advantage-from-irrational-scores-or-impossible-outcomes) preserves the final closure and preserves all primitive comparisons, since it replaces every $-\infty$ by the same sufficiently low value.

## 3. Constructing the experiment

For an acyclic graph choose rational $0<\lambda_i<1$ increasing along every edge. Make one primitive for each $C$-closed set $F$. Give its members score zero. Outside $F$, give the $x$ labels score one, the $y$ labels score two, and the endpoints score $M$, where $M>2$ and both $M\lambda_i$ and $M(1-\lambda_i)$ exceed two for every vertex.

These primitives respect all $C$ rules. An omitted edge label has at least one omitted premise in each of its rules, and an omitted vertex label has an omitted endpoint. The latter also verifies the common convex domination inequalities for $D$. Every first-degree nonmembership has a witness by taking $F$ to be the closure of the supplied set.

For each edge $i\to j$ add its own two primitives with these scores.
$$
\begin{array}{c|ccccc}
 &u&v& y_h & x_{ij}&\text{other edge labels}\\ \hline
 1&1&0&\lambda_h&\lambda_j&0\\
 2&0&1&1-\lambda_h&1-\lambda_i&0
\end{array}
$$
Both obey (1) and the same common convex domination inequalities. Their sum gives $x_{ij}$ score $1+\lambda_j-\lambda_i>1$ while all its rivals score at most one. Every edge label is now free. These are the only labels whose memberships differ between $C$ and $D$. Hence $C_1^f=C$ and $C_2^f=C_\infty^f=D$. Clearing one common denominator gives integer scores. ∎

## 4. Small examples and unbounded minimal obstructions

* A **six-label** counterexample uses $1\to2$ and $2\to1$. Then $P_N(C)$ is the identity for every $N\ge2$, yet the transition is impossible even at unlimited depth.
* A **four-label** counterexample for every $N\ge3$ uses one loop. Here $C$ generates $x$ from any pair of $u,v,y$, while $D$ only generates $y$ from $u,v$. In (2) the very same coefficient dominating $y$ necessarily dominates $x$.

In fact simple directed cycles of arbitrary length $q\ge2$ give **minimal forbidden restrictions** on $2q+2$ labels. Restriction to $Y$ means $A\mapsto C(A)\cap Y$ for $A\subseteq Y$, and similarly for $D$. After any one deletion the restricted transition is possible by two copies.

* Deleting an edge label breaks the cycle. Apply the theorem.
* Deleting a vertex label $y_h$ leaves an acyclic graph on the surviving vertices. Each incident edge label retains the implication from $\{u,v\}$ and just the rule in (1) with a surviving vertex label. Use the construction of Section 3, setting $\lambda_i=0$ in the edge row when the tail is missing and $\lambda_j=1$ there when the head is missing. The two edge scores are at most one individually, as required by $\{u,v\}$, and their sum is strictly above one. The closed-set primitives still apply.
* Deleting an endpoint leaves $D$ the identity. Each edge label is generated in $C$ by just one remaining pair. Use the primitive indicators of complements of all closed sets. These recover $C$ at one copy. For each label, split all rivals into two sets avoiding it, separating the two premises if needed. The indicators for the complements of the two closures sum to two at that label and at most one at every rival.

Realizations restrict further by simply removing columns. Thus every proper restriction passes. In particular, checking all subcatalogues up to any fixed size cannot suffice for the joint realization problem, even together with the global two-piece covering condition.
