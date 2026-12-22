# The fixed measurements needed to recover two profiles

**Graviterra · Quantitative convex geometry**

Let $x,y\in[0,B]^d$, $d\ge2$, and $0<g<B$. Somewhere $x$ leads $y$ by at least $g$, and somewhere $y$ leads $x$ by at least $g$. The two locations are unknown. A measurement gives the support value

$$
H(p)=\max(p\cdot x,p\cdot y)
$$

of their segment in a nonnegative direction. Recovery means determining the unordered pair. We choose the panel **before any answer arrives**. An integer direction is a word and its length is the sum of its entries. Let $k=\lceil B/g\rceil$.

| Resource | Exact minimum |
|---|---:|
| Number of measurements, even allowing nonnegative real directions | $d^2$ |
| Maximum integer word length, even allowing any finite number of measurements | $k+1$ |
| Number at that length cap with $e$ known erasures and $s$ arbitrary corruptions | $d^2(e+2s+1)$ |

All three minima are attained by measuring $k e_i+e_j$ for each ordered pair, repeating each direction $e+2s+1$ times in the damaged case. In fact **the directions are forced** at the minimum length cap. Pure directions may be shortened. These claims concern a fixed panel on a class of possible inputs. The previous adaptive problem in `ADAPTIVE-PAIR.md` allows the next query to depend on earlier answers and has no promised lower bound on the lead.

## An explicit decoder

Put $H_{ij}=H(k e_i+e_j)$ and compute

$$
R_{ij}=H_{ij}-k\frac{H_{ii}}{k+1}.
$$

Keep the **distinct coordinatewise minimal rows** of $R$. They are exactly $x,y$.

Indeed, $H_{ii}/(k+1)=\max(x_i,y_i)$. If $x_i\ge y_i$, the entire residual row dominates $x$. If $x_i\ge y_i+g$, then $kg\ge B$ forces $x$ to maximize all measurements in that row, ties allowed. The residual row equals $x$. Both $x$ and $y$ therefore occur, each row dominates at least one of them, and neither dominates the other. See [the decoder](../../../TetraStereo/Replication/PairDecoder.lean) and [the integer words](../../../TetraStereo/Replication/PairPanel.lean).

## Why the count and directions are forced

For each $i$ collect the measured rows satisfying

$$
p_i>0,\qquad gp_i\ge B\sum_{j\ne i}p_j.
$$

[These rows alone must span](../../../TetraStereo/Replication/PairNecessity.lean) $\mathbb R^d$. Set $y_i=0$, $y_j=B$ elsewhere. Vary $x_i$ in $[g,g+t]$ and the other $x_j$ in $[0,t]$. Take $0<t\le B-g$. For each row outside the collection with $p_i>0$, the strict reverse inequality persists for sufficiently small $t$ in the form
$(g+t)p_i\le(B-t)\sum_{j\ne i}p_j$. Rows with $p_i=0$ satisfy this as well. Finiteness gives one $t>0$ working for all rows. Thus $y$ supplies all outside answers. A nonzero vector in the common kernel of the collected rows would allow us to move $x$ from the center of its box without changing any measurement. The resulting unordered pair changes, contradicting recovery.

The $d$ collections are disjoint since $g<B$. This proves the lower bound $d^2$ without length restrictions. For integer rows of length at most $k+1$, a collected row positive also at $j\ne i$ has $p_i\ge k$ and hence is exactly $k e_i+e_j$. Missing this word leaves the $j$ coordinate invisible to the collection. Missing the pure direction puts the whole collection in the hyperplane $p_i=k\sum_{j\ne i}p_j$. Either contradicts spanning. This [classification](../../../TetraStereo/Replication/PairWords.lean) includes the boundary $kg=B$.

## Two kinds of error

**Missing or arbitrary readings.** We know the positions of at most $e$ erased readings. Another $s$ readings can take arbitrary values at unknown positions. Two different pairs can explain the same damaged data precisely when their clean lists can be made equal by deleting at most $e+2s$ positions. In one direction take the union of the erased positions and the two corruption sets. In the other, erase up to $e$ differing positions, partition the remaining differences into two groups of at most $s$ each and take a different list's answers on each group.

Consequently every forced direction needs at least $e+2s+1$ occurrences. This suffices because every allowed deletion leaves a complete panel. The [proof of the optimum](../../../TetraStereo/Replication/PairDamage.lean) counts all occurrences, including repeats. It concerns the minimum length cap.

**Small errors in every total.** Compare two admissible pairs on the canonical equal-length panel. If the two tables differ entrywise by at most $\epsilon$, put

$$
r=\epsilon+\frac{k\epsilon}{k+1}.
$$

Whenever $2r<g$, the two pairs admit a single matching with all coordinate errors at most $r$. Residual rows differ by at most $r$. Thus each true profile dominates, up to $r$, some competing profile and conversely. Two such steps cannot lead from one original profile to the other because that would contradict a lead of $g$. The matches therefore go both ways. This [stability estimate](../../../TetraStereo/Replication/PairPanel.lean) compares clean tables directly.

The constant is [attained in every dimension](../../../TetraStereo/Replication/PairDecoder.lean). Take $x=B e_i$ and $y=B(\mathbf1-e_i)$. Keep $y$ and change $x_i$ to $B-t$ and every other $x_j$ to $(2k+1)t$. Choose $t>0$ with $(2k+1)t\le B-g$ and $2(2k+1)t<g$. The data change by at most $(k+1)t$, and the best matching has error exactly $(2k+1)t$.

## Formal statements

All endpoints use namespace `Replication.PairPanel`. The index type can be any finite type of size at least two. For the length theorems the parameter `n` is $k-1$, so the formal inequalities are $ng<B\le(n+1)g$.

| File | Main declarations |
|---|---|
| `PairPanel` | `sufficient`, `word_cost`, `stable` |
| `PairNecessity` | `necessary`, `count_lower` |
| `PairWords` | `too_short`, `classification` |
| `PairDamage` | `corrects_iff`, `damage_lower`, `damage_upper` |
| `PairDecoder` | `decoder`, `sharp` |
