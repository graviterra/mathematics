# Three coordinates and three copies

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Each hidden profile belongs to $[0,1]^3$. Every profile $x$ has a real probability vector $p$ such that $p\cdot(x-y)\ge g$ for every other profile $y$. Take an arbitrary nonempty finite family of unknown size. For an integer word $b\ge0$ the reading is $\max_x b\cdot x$. The panel is fixed before seeing any answers.

The earlier *When three copies suffice* treated $d\ge 2m-1$ for at most $m$ profiles. Three coordinates behave differently. Here is the exact minimum number of readings with words of length at most three, retaining recovery after any $t$ deletions at known positions.

| Margin | Minimum | Mandatory directions |
|---|---:|---|
| $1/2<g<1$ | $9(t+1)$ | Each $2e_i+e_j$ |
| $g=1/2$ | $10(t+1)$ | Each $2e_i+e_j$ and $(1,1,1)$ |
| $0<g<1/2$ | Impossible | Even the complete panel fails |

Every mandatory direction needs $t+1$ occurrences. Pure words can be shortened.

## Why one exceptional family changes the answer

Call $i$ an anchor for $x$ if $x_i-y_i\ge 1/2$ for every rival $y$. The structural result is that at $g\ge1/2$ every profile has an anchor **except** in the single family
$$
  \{(1,1,0),(1,0,1),(0,1,1)\},
$$
which requires $g=1/2$. The witness for each of those profiles splits its weight equally between its ones.

Suppose $x$ lacks an anchor. Take any positive-weight coordinate in its witnessing distribution. A rival blocks the half-unit gain there, so another positive-weight coordinate must gain strictly more than half against that rival. Repeat there. We get two coordinates $i,j$ with $x_i,x_j>1/2$ and two different rivals $y,z$ with $y_j,z_i<1/2$.

To beat $x$, both rivals need a high value at the remaining coordinate $k$. It must be strictly above half, since equality forces their entire weight onto $k$, where they cannot also beat each other. To beat $z$, the row $y$ needs $y_i>1/2$, since equality would force all its weight onto $i$, losing to $x$. Likewise $z_j>1/2$. Now $x_k<1/2$, since equality or more forces $y$ to use $k$ alone or lose to $x$.

Consider the smallest of the six high entries, say $s=x_i$. Against $y$ the gain is nonpositive at $i,k$, so $p_j\ge1/2$. Against $z$ we have
$$
  1/2 \le p\cdot(x-z) \le (1-p_j)s+p_j(1-s) \le 1/2 .
$$
Equality forces $x_j=1$, $z_j=s$, and $p_j=1/2$. It also forces positive weight at $i$, hence $y_i=s$. Apply the same statement to the tied minimum $z_j$ to obtain $x_j=s$. Thus $s=1$. Each witness must now put half its weight on each of its two ones, forcing all three low entries to vanish. No fourth row can beat these three by half, since that would require weight at least half on each coordinate.

## How the panel distinguishes the families

An anchor $i$ makes $x$ maximal on every $2e_i+e_j$. A second family with the same readings has a maximizer of $3e_i$ lying below $x$ coordinatewise. Applying this in both directions gives equality for anchored families, because private leads forbid domination between distinct profiles.

The exceptional triangle gives the same answers as the singleton $\{(1,1,1)\}$ on **every** word omitting any coordinate, regardless of length. At length three only $(1,1,1)$ can distinguish them. Conversely, matching the triangle on $2e_i+e_j$ for $i\ne j$ forces a profile equal to one in both positions. Matching its total of two on $(1,1,1)$ forces the third position to be zero. This recovers the entire triangle. The other nine mandatory directions and impossibility below half follow from the existing pair lower bounds. The disjoint mandatory directions give the counts after deletions.

## Formal scope

* [ProbeTriangle.lean](TetraStereo/Replication/ProbeTriangle.lean) proves the structural theorem in `dichotomy`, including exclusion of extra profiles by `Valid.force`.
* [ProbePanel.lean](TetraStereo/Replication/ProbePanel.lean) defines `reading` as the finite maximum and `Recovers` by equality of those readings for finite nonempty families. The lemma `same_iff` proves the equivalence with mutual score bounds. The lower bounds apply this finite-family condition to pairs, the triangle and the singleton. The main results are `triangle_same`, `under_half`, `panel_iff`, `robust_iff`, `count_lower` and `count_upper`. They use the earlier pair-panel theory, the unit box and deletions at known positions.
