# Moving labels with arbitrary errors in the closure table

**Graviterra** · Quantitative reconstruction

This is a written extension of [Moving the labels](MOVING-LABELS.md). We count wrong **individual entries** $(x,A)$, where $x$ is a designated target and $A$ is a subset of the named labels. Errors can fall anywhere, including the comparisons used to control coordinates. Let $M_d(n,r;s)$ denote the worst minimum auxiliary count when up to $s$ such entries may be wrong. The competing labels and auxiliaries may all move.

**Theorem.** For fixed $d\ge2$ and any fixed $0<\beta<1/2$, uniformly for $1\le r\le n$ and $s\le 2^{\beta n}$,
$$
 M_d(n,r;s)=\Theta_{d,\beta}(r n^{d-2}).
$$
For $d\ge3$ the same holds for **every** fixed $0<\beta<1$. In these dimensions the one-dependent-label complete geometries still have worst cost of order $n^{d-2}$ in this entire range. For $d=2$ and $1/2\le\beta<1$ the order holds for $r$ above a constant depending on $\beta$. All lower examples are separated. The cost estimates hold even against competitors without separation.

We prove two finite forms. With two extra groups of $N$ labels each and $O_d(N)$ extra comparison mates, the first preserves the exact minimum $|B|$ under $s<2^{N-1}$ arbitrary errors. The second uses just one group and loses at most $\lfloor N/(N-\log_2 s)\rfloor$ auxiliaries when $1\le s<2^{N-1}$. Here $B$ is any nonempty selection of centres in the construction of the companion note, with all comparison targets and all selected centres and their upward guards observable. The empty selection is unnecessary.

## 1. Protecting all coordinate comparisons at once

Use the two implementations of Sections 2–6 of the companion note. We rely on finitely many signed bases at their designated comparison targets. For each required signing $S$ that is a nonmembership in the proof of Lemma 3, fix a witness strictly positive on its selected vectors and every forward auxiliary direction. Add a common set $F$ of $N$ new labels. Place them so every one of these witnesses is also strictly positive on all the new directions at its corresponding target. In the forward model this is possible by taking all of $F$ sufficiently near one chosen auxiliary. We may preserve all forward grid misses even after adding all of $F$ to their premises. Indeed, for each such miss fix a strict separator as well, and preserve all these finitely many inequalities.

In the affine model choose the auxiliary having the largest first horizontal coordinate, still strictly negative. Take distinct nearby new labels with first horizontal coordinate *larger* than this maximum. The original label hull is also above that maximum by Section 6, so separation persists. In the one-target model use an extreme ray of the auxiliary cone and choose distinct nearby rays outside it. Such rays exist by taking an exposed vertex of the compact section where coordinate zero is one, then moving slightly outside the section. The exposure argument in Section 8 needs only distinct rays outside the auxiliary cone. It therefore applies to these extra labels too, even if they have mixed signs. Positive rescalings preserve all answers at the origin.

In the competitor fix a signing $S$ and any $f\in F$. For each $T\subseteq F\setminus\{f\}$ consider the following block of entries at the comparison target.

* The set $S\cup\{f\}\cup T$ does not generate the target.
* Adding any one unchosen mate to that same set generates the target, since a matched pair is present.

For fixed $S,f$ the $2^{N-1}$ blocks are disjoint as sets of indexed questions. Hence under $s<2^{N-1}$ errors at least one whole block is correct. A strict separator for its first answer evaluates strictly negatively on each unchosen mate, since all other available vectors in the corresponding positive answer have strictly positive evaluations. It is positive on $f$ and all actual auxiliaries. This works separately for every $S,f$. No particular choice of $T$ needs to work twice.

The open orthant and determinant arguments in Sections 2–4 now apply verbatim with each $f$ acting as an extra auxiliary direction. In particular the frame is independent and all $f$ and actual auxiliaries have the required strict signs. Even if the competitor uses no auxiliaries the common numerator can be taken from any fixed $f$. This avoids any need to assume a correct answer to the single question previously used to rule out empty auxiliaries.

## 2. Exact protection with a second group

Before selecting $F$, include $N$ further positive comparison columns $J$ with coordinate zero normalized to one and all remaining coordinates positive and at most $\epsilon$ of (3) in every realization. For instance in the forward model choose $X_i$ near $2KL$ and $Y_i$ near zero on each such column. Require $2KL-1<X_i<2KL+1$ and $-1<Y_i<1$ for each $i$, using Lemma 4. Distinct small perturbations are allowed. In the one-target model choose the positive direction itself as the physical label. Include the corresponding comparison mates. The total label count including the mates is $O_d(m+N)$.

Extend every grid query by any subset of $J$. A hit using these extra columns still gives the first implication of (5) with an actual auxiliary. In fact the total weight on new columns is at most $H_v$ by coordinate zero, so in the necessity argument of Lemma 6 the star and horizontal errors are bounded by $(k+1)\epsilon H_v$ in place of $k\epsilon H_v$. The same estimates hold with this change since $K=100(3km+3mM+1)$ and $\lambda\ge(100k)^{16}$. Explicitly $(k+1)\epsilon H_{\max}<1/4$ and $k(k+1)\epsilon b_{\max}<1/10$, giving the same factor two. A forward miss remains a miss on every extension by the witness gap in Section 6. A forward hit stays a hit by monotonicity. One correct answer among the $2^N$ extensions of each query therefore suffices. At a centre it supplies the weight bound on one actual auxiliary. At an upward guard it implies a miss already without the extra columns. The disjoint intervals (7) force $|B|$ actual auxiliaries. The forward construction uses exactly that number.

## 3. Larger error budgets with a single group

Omit $J$ and use the same $F$ as in Section 1 for the grid extensions. All $2^N$ extensions of a centre hit are hits in the forward model, and all extensions of any miss are misses by the choice of $F$. In the competitor each member of $F$ has the same sign pattern as the auxiliary columns. Hence the necessity argument of Lemma 6 for a hit on an extension supplies a witness among the actual auxiliaries **or the included members of $F$**. This applies even if the actual auxiliary family is empty.

For every guard and every $f\in F$ at least one correct extension includes $f$, since $s<2^{N-1}$. Thus the converse in (5) forces the strict guard inequality for every $f$ and for every actual auxiliary. Consequently any such column with $W_t\le2H_v$ at a selected centre $t$ belongs to the region (7) for that centre. These regions are disjoint.

Say a centre is uncovered if no actual auxiliary satisfies its weight bound. If $a_t$ fillers satisfy the bound at an uncovered centre, every extension omitting all those $a_t$ fillers must err. Thus $s\ge 2^{N-a_t}$. For $s=0$ there are no uncovered centres. Otherwise $a_t\ge N-\log_2 s$ and the sets of capable fillers are disjoint. This proves
$$
 |Q'|\ \ge\ |B|-\left\lfloor\frac{N}{N-\log_2 s}\right\rfloor
 \qquad(1\le s<2^{N-1}).
$$

## 4. Asymptotic conclusions

Use the single group with $N=\lceil(1+\beta)n/2\rceil$. The displayed loss is at most a constant depending on $\beta$. There are $\Theta_\beta(n)$ remaining labels, so choose $m=\Theta_{d,\beta}(n)$ with a sufficiently small coefficient to fit the original construction and all its comparison mates. Pad with extra labels as in Sections 7–8 of the companion note. For large enough $r$ use the most populous centre totals from Section 7 and for bounded $r$ in $d\ge3$ use its one-target construction. Since $r\le n$ the same counting gives $|B|=\Omega_{d,\beta}(r n^{d-2})$. For $d\ge3$ this diverges uniformly in $r$, so the bounded loss does not affect the order. For $d=2$ it suffices to take $r$ larger than a constant depending on $\beta$.

For $d=2$ and bounded $r$, designate one target and place all $n-1$ other labels on the same ray from it, at distinct distances. Put a single auxiliary on the opposite ray. Every nonempty subset of those other labels generates the target. With no auxiliaries in a competing realization, a generic linear functional based at the target has at least $\lceil(n-1)/2\rceil$ strictly positive labels after possibly reversing its sign. Every nonempty subset of those labels gives a wrong answer. This exceeds $2^{\beta n}$ for sufficiently large $n$ if $\beta<1/2$. The upper bounds follow from exact pruning, completing the proof. ∎

The error measure here is the number of cells of a named closure table. Exponentially many errors may still be a vanishing fraction of all entries. No kernel replay or external peer review is claimed for this extension.
