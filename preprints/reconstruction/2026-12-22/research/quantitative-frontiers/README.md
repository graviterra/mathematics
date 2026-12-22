# What independent composition recovers, and what it costs

**Graviterra** · Quantitative convex geometry

The most useful object to retain from an additive experiment is the **first strict win for each proposed implication**, together with the size of the best win. The final convex geometry keeps only which implications survive forever. Two experiments can have the same final geometry and arbitrarily different first wins.

[Delay, margin and mixture](DELAY-MARGIN.md) · [The cost of moving all labels](MOVING-LABELS.md) · [From geometry to probe count](SCORES-AND-SHELLINGS.md) · [Verification](lean/README.md)

## 1. The common question

Keep one alternative fixed while adding the scores from independent slots. A family reports the maximum total. For a nonempty set $A$ of rivals, write $g_{ij}$ for the score of a proposed root $x$ minus the score of rival $i$ on probe $j$. Define
$$
 \gamma_N(x\mid A)=
 \max_{\substack{b\in\mathbb Z_{\ge0}^{p}\\1\le\|b\|_1\le N}}
 \min_{i\in A}\frac{(gb)_i}{\|b\|_1},
 \qquad
 \tau(x\mid A)=\min\{N:\gamma_N(x\mid A)>0\}.
$$
Take $\tau=\infty$ if no such word exists. Allowing all real frequencies gives
$$
 \gamma_\infty=\max_{w\in\Delta}\min_i(gw)_i
              =\min_{\pi\in\Delta}\max_j(\pi^\top g)_j.
$$
The second equality is the distinction between beating all rivals on one frequency and finding one mixture of rivals that blocks every probe. For real scores on finite labelled sets we have
$$
 x\in C_N(A)\ \Longleftrightarrow\ \tau(x\mid A)>N,
 \qquad
 x\in C_\infty(A)\ \Longleftrightarrow\ \gamma_\infty\le0 .
$$
Indeed a strict win on real frequencies persists at nearby rational ones. Clearing denominators gives a word. Thus the first-win table determines the entire sequence of closures. The signs of the continuous margins determine the final one. Empty input has empty closure.

For distinct profiles the final closure is a convex geometry. Its unique least generator is the set of extreme labels, those that cannot be added back from the others. To see uniqueness directly, perturb any nonnegative direction slightly to break finite ties while keeping a strict win. The unique winners suffice to attain the maximum in every direction by continuity. Every one of them is indispensable. The [chain construction](SCORES-AND-SHELLINGS.md#1-translating-a-score-table-to-a-shelling) gives the converse for finite convex geometries.

## 2. The sharp link

Suppose no word of length at most $h\ge2$ can beat any two of $m$ rivals together, but some word beats them all. Let $B>0$ bound each positive single-probe gain. Then
$$
 \boxed{\quad
 1+h+\cdots+h^{m-1}\ \le\ \tau\ \le\
                 \left\lfloor B/\gamma_\infty\right\rfloor .
 \quad}
$$
Both ends are attained on the same table. The [delay proof](histories.md) charges the losses on each short comparison to additional positions that a successful word must contain. The [margin proof](DELAY-MARGIN.md) uses the fact that an optimal real frequency needs at most $m$ probes, and each must serve a different rival. Rounding down then loses less than one positive gain per rival.

For three rivals and $h=3$, take
$$
 g=\begin{pmatrix}
 1&0&0\\
 -2&1&0\\
 -2&-2&1
 \end{pmatrix}.
$$
Every pair needs four copies. The shortest joint win is $(1,3,9)$, of length $13$. The optimal frequency is $(1,3,9)/13$ and the optimal rival mixture is $(9,3,1)/13$. Both certify the margin $1/13$. The reversed weights persist for every $h,m$. Equality in the margin bound forces precisely this triangular structure on the effective probes. Equality in delay alone leaves more freedom.

If only the edges of a graph $G$ are prohibited, still assuming each single probe beats at most one rival, let $M_h$ be the smallest possible delay and $\Gamma_h$ the largest achievable margin with positive gains capped at one. Both recover the chromatic number of the graph from their exponent,
$$
 M_h(G)=\Theta_G(h^{\chi(G)-1}),\qquad
 \Gamma_h(G)=\Theta_G(h^{1-\chi(G)}).
$$
The [graph theorem](DELAY-MARGIN.md#3-graphs-give-the-same-link) includes exact values for comparability graphs, subdivisions and every graph at $h=2$. The general exact value at $h>2$ remains open here.

## 3. From a strict win to actual reconstruction

A strict win exposes a label. Its size tells us whether we can read off the label's coordinates by changing one slot. This yields a direct conversion between the margin and measurement results.

Let unknown profiles lie in $[0,B]^p$, with every profile winning somewhere by at least $g>0$ per copy on real frequencies. Suppose the largest loss from rounding a continuous direction to exactly $N$ copies is bounded by $D/N$ for row range one. The profile differences here have range at most $2B$, so
$$
                         Ng\ge B+2BD
$$
suffices to recover all profiles from the words of lengths $N,N+1$. Indeed each profile wins at some word $b$ by at least $B$ in total. It remains a maximizer after adding any one probe. If $H$ denotes the measured maximum, then
$$
                \big(H(b+e_j)-H(b)\big)_{j=1}^p
$$
equals that profile. At other words this vector dominates some maximizer coordinatewise. No profile dominates another under the positive-margin assumption. Taking the distinct coordinatewise minimal vectors therefore recovers the family without knowing any winning words beforehand.

The following results specialize this link. The normalizations in the individual statements are essential.

* **How much can rounding hide?** For $m\ge2$ rivals with row ranges at most one, put $k=\min(N,\lfloor p/2\rfloor)$, $p\ge2$. The [worst loss](discrepancy.md) is of order $\min\{k,\sqrt{k\log(1+m/k)}\}/N$, whether using length $N$ or all lengths through $N$. The same order can occur when the sole nontrivial implication at $N$ disappears at $N+1$. The [entropy result](entropy.md) gives the exponential cost in rivals of hiding a fixed fraction of the maximum. A polynomial factor remains unresolved.
* **Which configurations achieve equality?** At three copies, [39 rivals on 27 probes](affine.md) can lose $2/3$ and [40 rivals on 40 probes](projective.md) can lose $27/40$. At these minimum probe counts the incidence patterns of affine and projective three-space of order three are forced, respectively. See also [small rival counts](small-margins.md), [six probes](six-probes.md) and [exact plateaus](plateaus.md).
* **How many readings suffice?** If every profile leads by $g$ on some single coordinate, $0<g<B$, $p\ge2$, take $t=e+2b$ for $e$ erasures and $b$ corruptions. The [exact minimum fixed panel](panels.md) has $p(p+t)$ readings with unrestricted word lengths. At the shortest feasible cap $1+\lceil B/g\rceil$ the count is $p^2(t+1)$. The [frequency version](frequency-cost.md) allows leads attainable only on mixtures of coordinates. The [three-copy transition](three-copies.md) gives exact strong-margin thresholds.

## 4. From the final closure back to the cost of a representation

Keep the complete closure table and forget the numerical scores. In a generalized convex shelling, a label enters the closure exactly when its point lies in the convex hull of the input points and some fixed auxiliary set. Now $d$ denotes *ambient Euclidean dimension*. There is no requirement that it equal the number $p$ of probes.

Among $n$-label data realizable in fixed dimension $d\ge2$, preserving all answers for $r$ designated targets has worst minimum auxiliary cost
$$
                      \boxed{\Theta_d(r n^{d-2})}.
$$
The [upper bound](SHELLING-COST.md) keeps a subset of the supplied auxiliary points. The [lower bound](MOVING-LABELS.md) allows the competitor to move every point, including every label. One target costs order $n^{d-2}$ and the complete geometry costs order $n^{d-1}$. In particular three dimensions give linear and quadratic costs.

The lower examples encode independent bits in individual questions with $d$ premises. [Protecting those questions](MOVING-ERRORS.md) preserves the order for up to $2^{\beta n}$ arbitrary errors anywhere in the closure table for every fixed $0<\beta<1$ when $d\ge3$, with the planar qualifications given there. This number of errors can still be a vanishing fraction of the table.

Finally, [counting the same bits in the score model](SCORES-AND-SHELLINGS.md) shows that some such geometries require $\Omega_d(n^{d-2}/\log n)$ primitive score probes for every fixed $d\ge3$, even with unlimited copies. A small ambient dimension alone gives no constant budget for the original experiment.

## 5. Evidence and boundaries

**Kernel replay.** The [nine new Lean modules](lean/README.md) prove finite pruning bounds and the rational fixed-placement grid with its sharp indexed error law. There are 33 distinct axiom reports. The [earlier Graviterra package](prior/README.md) contributes 23 separate modules and 85 earlier reports. Its proof sources and recorded evidence are preserved here, with local links and Graviterra attribution in the companion copies of its notes.

**Written results.** The exact arbitrary-gain delay proof, its margin and graph consequences, the asymptotic interpolation, the movable-label argument, arbitrary-error extension, score lower bound and the new margin and panel results are written proofs. The six-probe table includes a finite enumeration. Internal mathematical and code reviews provide additional checks. There has been no external peer review or determination of publication priority.

For integrity, run `sha256sum --check MANIFEST.sha256` from this directory. The archived replay records and source hashes identify the precise scope of both verification groups.
