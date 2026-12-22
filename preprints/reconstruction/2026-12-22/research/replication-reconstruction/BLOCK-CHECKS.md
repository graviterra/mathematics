# Attaining the minimum number of tests with fewer copies

**Graviterra** · Independent composition

[Research guide](CONVEXITY.md) · [One root](ONE-ROOT.md) · [Probe counts](PROBES.md)

Fix a root $z$ and partition all leaves into $m\ge1$ blocks of sizes
$q_i\ge2$. Every leaf is free. A set of leaves generates $z$ precisely
when it contains some whole block. Let $p_N$ be the minimum number of
primitive real score tests realizing this closure both through degree $N$
and over all degrees under the [additive word rule](THEOREM.md). Put
$D=\sum_i(q_i-1)$ and let $b$ count the blocks of size two.

**Claim.** The minimum possible number of tests is attained whenever

$$
 N\ \ge\ m-\min\{\lfloor m/3\rfloor,\lfloor b/2\rfloor\},
 \qquad p_N=p_\infty=D+1.
$$

In particular $m$ copies suffice for arbitrary block sizes. For $m$
pairs the bound improves to $\lceil 2m/3\rceil$ copies with just
$m+1$ tests. This is an upper bound on the required copy count. No
optimality in the number of copies is claimed.

## 1. Tests and the lower bound

Subtract the root score from every primitive test, so $z$ scores zero.
A signed row lists one score per leaf. A word is a sum of rows with
nonnegative integer multiplicities, its cost the sum of these
multiplicities.

Within each block the zero vector must be coordinatewise dominated by a
convex combination of the leaf profiles. Otherwise separation from their
downward convex hull gives a nonnegative separating normal, approximable
by a rational one. Clearing denominators would give a word beating the
whole block at $z$. Each weight of this combination is positive since no
proper subset of a block generates $z$.

Subtract from every row, separately in each block, its mean for these
weights. These means are nonnegative. The centered rows positively span
the $D$-dimensional space of blockwise zero-mean vectors. To see this,
choose one omitted leaf per block. A word must score strictly negatively
on all remaining leaves because they do not generate $z$. After centering
it still does, so its score at every omitted leaf is positive. For any
nonzero functional on the centered space, express its value on a row
as a weighted sum of the coordinates, using the block weights above
and arbitrary coefficients. In each block omit a leaf of minimum
coefficient. Subtract that minimum from all coefficients in the block.
The resulting word has strictly negative functional value because some
block has nonconstant coefficients. Thus no nonzero functional is
nonnegative on all the rows. By separation of finitely generated cones
this proves positive spanning. At least $D+1$ rows are required.

For the construction it suffices that each row have mean zero for
some fixed positive weights in each block, that every choice of one
omission per block be achievable with all other scores negative, and
that every leaf uniquely win some word with positive score. Indeed the
mean ensures full blocks generate $z$ at every degree. Every set
avoiding a full block is contained in one of the omission patterns.
The unique wins protect all free leaves.

## 2. A single block of any size

The construction has **one shared baseline row** $B$. Each component
described below specifies its own coordinates of that same row. All
other rows are private to a component and zero elsewhere.

In an ungrouped block of size $q$, designate a default leaf $0$.
Let $g_j$ be one at leaf $j$ and $-1/(q-1)$ elsewhere. Start with

$$
 B=2g_0,\qquad R_j=4g_j-2g_0\quad(j\ne0).
$$

Then divide every nondefault leaf's column by four. The rows have
mean zero with weights proportional to one on the default and four
on the others. $B$ selects the default. Both $B+R_j$ and $R_j$ alone
are strictly positive at $j$ and strictly negative at every other
leaf. The largest score on $B$ is two, and on $B+R_j$ it is one.
Ignoring all triple constructions, this already attains $D+1$ rows
by degree $m$. Use $B$ once and one private row per nondefault
omission, dropping $B$ if every omission is nondefault.

## 3. Combining three blocks

Group two pairs and one block of size $q\ge2$. First take $q=2$.
In each pair write a single signed score $s$ to mean that its two
leaves have scores $s,-s$. Put the potentially larger block in the
middle. Use the following restrictions of the shared baseline and
three private rows.

| Row | First pair | Middle pair | Last pair |
|---|---:|---:|---:|
| $B$ | $-2$ | $-3$ | $-2$ |
| $X$ | $-4$ | $2$ | $3$ |
| $Y$ | $3$ | $2$ | $-4$ |
| $Z$ | $3$ | $2$ | $3$ |

The table below covers all eight ways to select which leaf of each
pair scores positively. The last four selections also work **without**
$B$, an important feature when the full budget is in use.

| Private rows | With $B$ | Without $B$ when needed |
|---|---|---|
| None | $(-2,-3,-2)$ | |
| $X$ | $(-6,-1,1)$ | |
| $Y$ | $(1,-1,-6)$ | |
| $Z$ | $(1,-1,1)$ | |
| $X+Y$ | $(-3,1,-3)$ | $(-1,4,-1)$ |
| $X+Z$ | $(-3,1,4)$ | $(-1,4,6)$ |
| $Y+Z$ | $(4,1,-3)$ | $(6,4,-1)$ |
| $2Z$ | $(4,1,4)$ | $(6,4,6)$ |

### An arbitrary middle block

If $q>2$, name the default middle leaf $0$, the second leaf $1$,
and the others $2,\ldots,q-1$. The first and last pair scores above
stay unchanged. In the middle block replace the signed pair scores
by the following lists, where the final column repeats at every
additional leaf.

| Row | Leaf 0 | Leaf 1 | Each additional leaf |
|---|---:|---:|---:|
| $B$ | $3$ | $-11/4$ | $-1/(4(q-2))$ |
| Each of $X,Y,Z$ | $-7/4$ | $2$ | $-1/(4(q-2))$ |

All these lists sum to zero. The top four choices with baseline in
the previous table select leaf 0, the bottom four select leaf 1 with
or without baseline. In particular the largest score on $B+Z$ in the
whole triple is at most $5/4$.

For each additional middle leaf $j$, add one private row $T_j$ giving
the first and last pair signed scores $-1/2$ each. In the middle
give $j$ score $4(q-1)$ and every other leaf score $-4$. Then
$T_j$ plus one of the four choices $0,X,Y,Z$ selects leaf $j$ with
any desired outer signs, whether $B$ is present or absent. Indeed
the outer signs in the four cases are $--,-+,+-,++$ respectively.
On each undesired middle leaf the added score from $B$ and the
optional private row is at most three, so it stays negative.
The triple uses $3+(q-2)$ private rows, exactly its contribution to $D$.

## 4. Combining the components and exposing the leaves

Use $t=\min(\lfloor m/3\rfloor,\lfloor b/2\rfloor)$ disjoint triples,
reserving two pairs per triple before filling the middle blocks. Leave
$s=m-3t$ ungrouped blocks. There are $D$ private rows in total.

For any pattern, first plan to use $B$ once, plus up to two private
rows per triple and one per ungrouped block. If any component uses
less than its allowance, this fits $2t+s$ slots. Otherwise every
component uses its full allowance and each works without $B$, so
drop that row. In either case the cost is at most $2t+s=m-t$.

It remains to expose each leaf over the entire universe.

* Each ungrouped nondefault leaf is exposed by $R_j$ alone. For a
  default leaf use $B$, one $R_j$ in every other ungrouped block,
  and $Z$ in every triple. The target scores two, all competitors
  at most $5/4$.
* In a triple the two negative-sign outer leaves win uniquely on
  $X$ and $Y$, respectively. The positive-sign outer leaves win
  on $Y+Z$ and $X+Z$, respectively. The middle leaf selected by a
  positive sign (leaf 1) wins on $X+Y$. Each additional middle leaf
  wins on its $T_j$. These tests have zero scores off their triple.
* The default middle leaf (negative sign, leaf 0) wins on $B$ plus
  one $Z$ in every other triple. It scores three, all competitors
  at most two.

All these words use at most $2t+s$ slots, including the cases of a
single component. This proves the claim. All rational scores can be
scaled simultaneously to integers without changing a comparison.
