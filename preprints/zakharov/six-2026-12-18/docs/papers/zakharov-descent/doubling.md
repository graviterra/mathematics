# Adding labels inside a remaining comparison

[Changing the equations](exchange.md) · [Elimination](pairing.md) · [Dimension six](README.md)

Deleting a few labels can destroy a nonrational system of prescribed readings. The deleted labels need not be restored at their original sites. We give a rule for adding labels **even on a support where a projected comparison remains possible**. The simplest case uses one coefficient of an affine relation to set the new gap. It works over the algebraic numbers before descent as well as over the rationals after descent.

## A criterion in one remaining coordinate

Write $Q$ for a rational projection with constant row and $t$ for one further row. Initially suppose $(Q,t)$ is rational hollow. A support is active if it admits a strictly positive probability vector $x$ and a signed integral vector $z$ of sum one with $Qx=Qz$. Supports have at least two labels. Let $D_I=\ker_{\mathbb Q}(Q|_I)$, extended by zero.

Choose some labels $A$ to double. Keep each original label and give its extra copy the same projection but height $t_a+\delta$, with a common nonzero gap. It suffices that on each active $I$ meeting $A$ some nonempty set $H_I\subset I\setminus A$ satisfies
$$
I\setminus(A\cup H_I)\ne\varnothing,\qquad
t|_{D_I}=\delta\,\mathbf 1_{H_I}|_{D_I}. \tag{1}
$$
One may choose a different gap in each connected component of the incidence graph between $A$ and the active sets it meets. Gaps on labels with no incidences are unrestricted and nonzero.

**Proof.** Aggregate a proposed comparison over the original labels. If only one original label occurs, two different heights exclude the comparison. Otherwise its projected support is active. On this support subtract the affine function of $Q$ equal to $t-\delta\mathbf1_{H_I}$ on the old labels. It exists by (1) and takes the same values on copies. Divide by $\delta$. The heights now belong to $\{0,1\}$, with both a forced zero and a forced one among the undoubled labels. Their positive mean is strictly between zero and one and their signed mean integral. This is impossible. $\square$

In particular, consider a circuit $I$, meaning that $D_I$ has dimension one and its generator $g_I$ has no zero entry on $I$. The latter condition is automatic for an active support of nullity one because $x-z$ has no zero coordinates there. If $a$ belongs to just this one active support and $|I|\ge3$, choose any $b\in I\setminus\{a\}$ and use
$$
\delta=\frac{t g_I}{g_I(b)}. \tag{2}
$$
The numerator is nonzero by hollowness. More generally any set of at most $|I|-2$ labels belonging only to this circuit can be doubled at once. Leave $b$ and at least one other label undoubled. The formula is invariant under rescaling $g_I$.

A circuit of size two already consists of two labels at the same projection. A third on that line is impossible. In a circuit of size three the rule adds one, and in a circuit of size five it can add three. The latter size occurs, for example, with four independent projected vertices and their centroid.

## Private labels of a two-coordinate system

Let $P$ be a rational projection with two free coordinates over $K=\overline{\mathbb Q}$. Take all maximal supports $J$ admitting a projected comparison on multiple sites. Each contains every label of every incident site. Call a label private if it belongs to exactly one $J$. On each $J$ under consideration take a rational-valued primary row $r$ with nonzero height covector, write $Q=(P,r)|_J$ and let $t$ be a complementary height row. Call the active supports of $Q$ the surviving supports.

Formula (2) doubles private labels even if $t$ is algebraic. Require each selected label to lie on only one surviving support, that support to be a circuit and at least two labels there to remain undoubled. Also allow private labels on no surviving support at all. Indeed $tg_I\ne0$ by admissibility since otherwise all original evaluation rows on $I$ are in the span of $Q|_I$. Invert the two covectors to add the specified gap in $t$ while fixing $r$. After aggregation any proposed violation using a new label lies in the unique list $J$, including a test confined to a single site. The primary reading is retained. For at least two old labels the preceding proof recovers an actual binary row on the new support. Its coefficients may be algebraic because its **values** are rational. A pair above one old label is separated directly. The enlarged array is therefore admissible.

Consequently an array of maximum admissible size cannot have a private label on a unique surviving circuit of size at least three. This conclusion applies **before** seeking a rational realization.

### A geometric consequence of maximality

Suppose every surviving support on $J$ has nullity one. In an array of maximum admissible size every private label is either in a pair with the same $Q$-projection or projects to a vertex of $\operatorname{conv}Q(J)$ incident to at least two surviving circuits. In the latter case it has no duplicate in $Q$.

Indeed a nonvertex yields an active support consisting of all labels on its minimal face. Use the point itself on the signed side and any strictly positive representation on the face, available by relative interior. Another active support containing this label could be enlarged by replacing part of the label's mass by the full-face representation. The union is active. No active support can strictly contain another, since its one-dimensional relation space has full support. Thus the nonvertex belongs to a unique circuit of size at least three, impossible. A duplicated projection gives a two-label circuit, precluding any larger active support through it. Now apply the preceding doubling rule.

In dimension six with the full rational projection of dimension four, $P(J)$ has affine dimension at most three. Indeed a projected comparison mean in the interior of the full projected hull would give a comparison on the entire array against all global rational rows. The $Q$-projection thus has dimension at most four. In deficiency one on $J$, $Q$ spans its rational rows and the same boundary argument bounds the dimension of a surviving circuit by three. Circuit sizes are then at most five.

## Changing the remaining readings before doubling

Suppose again that every surviving support of $J$ is a circuit. Let $V$ be its private labels, and let $G$ have one row $g_I$ per surviving circuit. The entries in $t$ at $V$ are free to change. Indeed they do not affect any other maximal support, and on $J$ the only conditions to preserve are $tg_I\ne0$ for all $I$. This suffices even over $K$, since then the projected rows and the complementary coordinate span the whole row space on every surviving circuit.

**Proposition.** If a private label $a$ belongs only to circuits of size at least three and the rows of all circuits meeting $V$ are independent on the columns $V$, the label can be doubled. This includes arbitrarily many circuits through $a$.

For each incident circuit choose $b_I\ne a$ on it. Prescribe $tg_I=g_I(b_I)$ there, and retain the original nonzero values on all other circuits. The required changes in $t$ exist by surjectivity of the indicated submatrix, and rational data give rational changes. Now use the gap one at $a$. More generally double a collection of private labels leaving at least two untouched labels on every circuit it meets, and choose $b_I$ among the untouched labels. The same proof works. The independence need only hold for the rows at the affected circuits **modulo** the spans of the unaffected rows restricted to $V$.

In particular, for every private $a$ of a maximum array outside the duplicate pairs, there must be a linear dependence of the rows restricted to private labels with a nonzero coefficient at some circuit through $a$. Its existence is a testable obstruction. The following stronger test allows such dependencies.

Fix any selected set $A$ of private labels and any choices of the two nonempty groups of untouched labels in (1). Partition the affected circuits into components via their selected labels. On the unknown new private heights and one variable gap per component solve
$$
\sum_{a\in V}g_I(a)t'_a-\delta_{[I]}\sum_{a\in H_I}g_I(a)
=-\sum_{a\notin V}g_I(a)t_a
$$
for every affected circuit. Keep each gap and every unaffected $t'g_I$ nonzero, testing that none vanishes identically on the affine solution space. This is an exact linear test for (1) with these choices. The desired lift follows by avoiding a finite union of proper hyperplanes. Enumerating the choices is finite.

## Use after deleting labels in dimension six

Apply the [deletion theorem](exchange.md#paying-for-the-exceptional-equations-with-at-most-three-labels) under its stated four-support and kernel hypotheses. That construction retains the rational primary readings on the remaining labels. If they become affine in $P$ on a restricted list, choose a height covector annihilating its projected relations, as supplied by the retained line constraint there, and add the required projected correction. Keep the lists restricted to undeleted labels. Each still contains every remaining label of each of its incident sites.

If $k$ labels were deleted, it suffices to find $k$ eligible private doublings across those lists. In particular when every surviving support is a circuit, let $p_I$ count its private labels that lie on no other surviving support, and let $p_0$ count private labels on no surviving support, summed over the lists. A sufficient condition is
$$
p_0+\sum_{J}\sum_{I\text{ surviving in }J}\min(p_I,|I|-2)\ \ge\ k.
$$
One can improve this by the preceding linear test. Since $k\le3$, a single five-label circuit with three such private labels recovers even the largest loss. The argument addresses the specified branch of the residual pairing system. Large overlapping systems need not meet this capacity condition.
