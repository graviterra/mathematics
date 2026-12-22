# When three copies suffice

**Graviterra** · Quantitative convex geometry

This resolves a strong-lead endpoint of [the private-frequency problem](frequency-cost.md). Let $d\ge2m-1$ and $m\ge2$. A hidden set of at most $m$ profiles in $[0,B]^d$ reports the maximum additive score on each word. Every profile beats all rivals by at least $g$ at some real probability vector. We want exact recovery from a fixed panel of words of length at most three. Set $a=1+e+2b$ for $e$ erasures and $b$ arbitrary corruptions. The clean case has $a=1$.

## 1. The transition

For **at most three profiles** in $d\ge5$, the exact minimum count is

| Margin | Minimum count at length cap three |
|---|---:|
| $3B/4\le g<B$ | $ad^2$ |
| $2B/3\le g<3B/4$ | $a\binom{d+2}3$ |
| $0<g<2B/3$ | Impossible even adaptively |

Every direction of length three is forced in the middle interval. Pure directions can be shortened.

**General theorem.** Write $r=m-1$ and $\delta=1-g/B$.

* If $\delta>1/(r+1)$ no panel can succeed, even adaptively.
* If $\delta\le1/(2r)$ the exact count is $ad^2$.
* If $1/(2r)<\delta\le1/(r+1)$, set $h=\lfloor1/\delta\rfloor-r+1$, so $2\le h\le r$. The optimum, up to absolute constants, is
$$
                N_3\asymp ad^2+d^3/h+a d^3/h^2.                \tag{1}
$$
  For $h=2$ the exact answer is $a\binom{d+2}{3}$.

Thus the shortest possible cap is exactly three when $g/B\ge1-1/m$, and is larger otherwise. Pairs alone force at least three. The dimension condition gives enough coordinates for the lower examples.

## 2. Short certificates

Normalize $B=1$. For each true $x$ a witnessing frequency $q$ exists on at most $r$ coordinates by the linear program maximizing its least lead, as in [Section 6 of the panel note](panels.md). For each rival $y$ put
$$
 z_i(y)=1-x_i+y_i\ge0,\qquad \sum_i q_i z_i(y)\le\delta.
$$
If some $q_i\ge2\delta$, then $x_i-y_i\ge1/2$ for every rival. The word $2e_i$ has lead at least one and $x$ wins on all its one-letter extensions. This case is guaranteed for $\delta\le1/(2r)$.

Otherwise every $q_i<2\delta$. If $l$ coordinates satisfy $q_i\ge\delta$, then $1<(r+l)\delta$, giving $l\ge h$ in the intermediate range. Choose any $h$ such coordinates and call the set $T$. For each different $i,j\in T$ we have $z_i(y)+z_j(y)\le1$ for every rival. Thus $x$ has total lead at least one on $e_i+e_j$. It maximizes both pure coordinates because $z_i(y),z_j(y)\le1$, and wins on every one-letter extension.

The baseline consists of $a$ copies of every $2e_i+e_j$ including $3e_i$. These directions are forced by the pair subclass, by local spanning in [Sections 2–3 of the panel note](panels.md), since $g\ge1/2$ in every feasible case and $g<1$. Consider two families agreeing after deletion of any $a-1$ positions. This deletion criterion is equivalent to the stated damage guarantee.

Fix $x$ in the first family. In the pure case any maximizer of coordinate $i$ in the second family lies coordinatewise below $x$ by the extension readings. In the other case it suffices that one pair $i,j\in T$ retain all its extensions. Write $h_i=H(e_i)$ from the pure reading. We have $H(2e_i+e_j)=2h_i+h_j$, so some profile in the second family maximizes both coordinates. The extension readings $H(e_i+e_j+e_k)=h_i+h_j+x_k$ place that profile below $x$ coordinatewise. Applying the argument both ways forces equality of the families since each is a coordinatewise antichain. This proves the smaller exact count and the all-directions upper bound.

## 3. Making a single coordinate invisible

Use $r$ active coordinates, $r$ other coordinates private to the rivals, and one extra coordinate $b_0$. All unused entries are zero. The candidate scores $1-\epsilon$ on every active coordinate and a variable $\gamma\in(0,\epsilon/2)$ at $b_0$. Each rival scores one at $b_0$ and at its own private coordinate. Its only other nonzero entry is on its own active coordinate. This entry is $1/2+\epsilon$ for a chosen set $T$ of $h$ active coordinates, and one for the others.

Use $h=1$ in the impossible case and the stated $h$ in the intermediate case. In both, $(r+h)\delta>1$. Give weight two to the active coordinates in $T$ and one to the other active coordinates, and normalize. Each rival scores at most $(1+2\epsilon)/(r+h)$, so the candidate wins by more than $1-\delta$ for sufficiently small $\epsilon>0$. Each rival has lead one on its private coordinate.

Only triples of the form
$$
                 e_{b_0}+e_i+e_j,\quad i,j\in T,\quad i\ne j
$$
can reveal $\gamma$. Indeed, with $b_0$ and at most one active letter the candidate loses to the rivals' contribution of one at $b_0$. With two active letters including one outside $T$, the corresponding rival scores at least two. If the same letter in $T$ occurs twice, its rival exceeds two. Without $b_0$ the answer is unchanged. This proves impossibility for $h=1$. In the intermediate case every $b_0$ and every disjoint $h$-set $T$ can be used, and at least $a$ of these triples counting multiplicity are required.

## 4. Counting the triples

At each $b_0$ form a multigraph on the remaining coordinates. Each triple of distinct coordinates containing $b_0$ supplies its other pair as an edge. Every $h$-set must span at least $a$ edges. For $h=2$ every triple is forced $a$ times. With the baseline this gives $a(d^2+\binom d3)=a\binom{d+2}3$.

In general, averaging gives at least $a\binom{d-1}2/\binom h2$ edges. Even ignoring repeats, independence number below $h$ forces $\Omega(d^2/h)$ edges. Indeed a uniform random vertex ordering selects an independent set of vertices preceding all their neighbors, of expected size $\sum_v1/(1+\deg v)$. Apply Cauchy–Schwarz and $d-1\ge2h$. Sum over $b_0$ and divide by three to account for each triple. This gives the lower bound in (1).

Conversely, construct a multigraph on all $d$ coordinates with at least $a$ edges in every $h$-set. If $a>\binom h2$, repeat each edge $\lceil a/\binom h2\rceil$ times. Otherwise partition as evenly as possible into
$$
                   l=\left\lfloor h^2/(2a+h)\right\rfloor
$$
classes and include all within-class edges. The integer $l$ is positive and every $h$ vertices span at least $(h^2/l-h)/2\ge a$ edges by Cauchy–Schwarz. Either construction uses $O(d^2/h+a d^2/h^2)$ edges.

For each edge occurrence $ij$ allocate a separate bundle of one copy of $e_i+e_j+e_k$ for each $k$ different from $i,j$. Keep copies in different bundles separate even if the directions coincide. The other two extensions are in the baseline. At most $a-1$ deletions spoil at most $a-1$ bundles. Every $T$ thus retains a complete pair. Section 2 proves recovery and gives the cost in (1). ∎

These are written proofs. Exact intermediate counts for $h>2$ and the sharp transition for smaller $d$ remain open here.

