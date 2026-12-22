# A ball around the AND–coin midpoint contains no path

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Theorem.** In any object satisfying (O1)–(O7) on the unrestricted coordinate universe, use bits and put $P=Z\land W$, $Q=Z$ for two independent fair bits. Identify reports with their positive unit flags. For the metric midpoint $M$ of these two flags,
$$
 \boxed{\displaystyle\inf_{x\ \mathrm{admissible}} d(F(x),M)>0.0003.}
$$
The infimum permits signed paths, changing supports, arbitrarily many levels and arbitrarily large auxiliary alphabets. The bound is uniform over objects and fields. Every fixed interior point of this segment has a positive such separation. This strengthens the [exact exclusion](deformation-leap.md#8-an-intrinsic-obstruction-in-every-full-object) to exclusion from the closure. The numerical constant is deliberately conservative. This is a written proof.

We use the [metric and grid identities](heights.md), the [information upper bound](information.md), [data processing](full-pairing.md#1-two-consequences-of-the-axioms) and [replication](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11). In particular for ordinary reports $A,B$,
$$
 0\le[A,B],\qquad
 d(A,B)^2\le2\big(H(A\mid B)+H(B\mid A)\big).
$$
The distance estimate follows by the triangle inequality through $(A,B)$. Pairings increase on refining either report. The flag sum $\boxplus$ is twice the metric midpoint.

Write $J=(P,Q)$, $j=H(J)=3/2$, $h=H(P)=h_2(1/4)$ and $k=[P,Q]$. Fix $\lambda>0$ and put $S=P\boxplus\lambda Q$. We first work at this unnormalized scale.

## 1. A test for information outside the joint report

Let $L$ be any positive path flag. Write its nested reports $A_0,\ldots,A_r$ in order of increasing refinement, with $A_0$ constant. The successive entropy increments have weights $\alpha_1\ge\cdots\ge\alpha_r\ge0$. Put $\alpha_{r+1}=0$ and $b_i=\alpha_i-\alpha_{i+1}$. Thus $L$ is the chain sum of $b_i A_i$ by (O2) and interpolation. Denote by $A_t$ its report at time $t>0$, using the last index with $\alpha_i\ge t$ or the constant if none. Then
$$
 \boxed{\displaystyle
 D=\sum_i\alpha_i^2 H(A_i\mid A_{i-1},J)
   =\int_0^\infty 2t\,H(A_t\mid J)\,dt
   \ \le\ d(L,S)^2.}                                      \tag{1}
$$
The first equality is telescoping. We prove the inequality by extracting independent labels at *all* levels at once.

Use $m$ independent copies, with a superscript $(m)$ denoting the unnormalized product. Set $S_m=P^{(m)}\boxplus\lambda Q^{(m)}$. Then
$$
 d(L^{(m)},S_m)=\sqrt m\, d(L,S).
$$
Indeed (O7) preserves all finite construction ranks on normalized copies. Express a construction by variables in individual cuts or whole spaces, homogeneous linear equations and projection. The solution dimension is the sum of the domain dimensions minus the rank of the column image. Subtract the dimension with output fixed to zero to get the projection dimension. These are (O7) tests. Approximation by finite grids passes the identity to the interpolated flag and its distance to the third flag. This argument applies to signed paths as well.

For each $i$ bin $A_i^{(m)}$ against the side information $(A_{i-1}^{(m)},J^{(m)})$ at rate $r_i=H(A_i\mid A_{i-1},J)$ approached from below. The [elementary binning and correction proofs](information.md#3-a-counting-lemma) give labels $D_i$ with
$$
 H(D_i)=mr_i+o(m),\quad H(D_i\mid A_i^{(m)})=o(m),
$$
jointly uniform on a product and independent of $J^{(m)}$. Indeed before correction the earlier labels are functions of the side information, so the joint error in total variation is bounded by the sum of the individual errors. Append one independent coordinate of the product label size, then rebalance the whole label tuple in each $J^{(m)}$ cell, changing an $o(1)$ fraction. An error bit and the label on error cost $o(m)$. A zero rate uses a constant label. The number of layers is fixed as $m$ tends to infinity.

Put $B_m=\boxplus_i\alpha_i D_i$, a weighted product of independent uniform labels. Then $\|B_m\|^2=mD+o(m)$ and $[B_m,S_m]=0$. To see the latter, relabel so all labels are fresh coordinates disjoint from the report $J^{(m)}$. This is possible by exact independence and the extra divisibility just arranged. The path with all those coordinate weights negated is opposite to $B_m$, by (O2) on each coordinate and disjoint addition. Both signs pair to zero with each of $P^{(m)},Q^{(m)}$, hence nonnegatively with $S_m$. Their pairings sum to at most zero by superadditivity against their zero sum.

For $\ell\ge i$ we have $[A_\ell^{(m)},D_i]\ge H(D_i)-o(m)$. Indeed adjoining $D_i$ to $A_\ell^{(m)}$ changes the flag by $o(\sqrt m)$ and the enlarged report contains $D_i$. For other indices use nonnegativity. Superadditivity on both sums gives
$$
 [L^{(m)},B_m]\ge\sum_i\alpha_i\sum_{\ell\ge i} b_\ell (mr_i-o(m))=mD-o(m).
$$
The difference of the two pairings with $B_m$ is bounded by $\sqrt m\,d(L,S)\|B_m\|$ by (2) of [the height proof](heights.md). Dividing by $m$ proves (1), including $D=0$.

## 2. Rounding every layer to the same three outcomes

For each $A_i$, if in every $J$ cell some label has conditional probability strictly over $1/2$, let $R_i$ return that majority label of the cell. Otherwise set $R_i=J$. These are nested coarsenings of $J$. A majority label projects to a majority at every coarser level, and once a level lacks a strict majority in a cell so do its refinements.

We have the uniform estimate
$$
 H(A_i\mid R_i)+H(R_i\mid A_i)\le9 H(A_i\mid J).             \tag{2}
$$
Write $H_*=H(A_i\mid J)$. If a majority fails, one cell of mass at least $1/4$ has entropy at least one, giving the bound $H_*+j\le7H_*$. Otherwise let $e_c$ be the error probability in each cell, $p_c$ its mass and $e=\sum_c p_c e_c$. Then $H_*\ge\sum_c p_c h_2(e_c)\ge2e$. Moreover
$$
 h_2(e)\le\sum_c h_2(p_c e_c)
 \le\sum_c p_c h_2(e_c)+4e.
$$
The first bound uses the separate error indicators. For the second, $h_2(u)\le u\log_2(1/u)+u\log_2(\mathrm e)$ and $p_c\ge1/4$ suffice. Hence $H(R_i\mid A_i)\le h_2(e)+e\log_2 3\le4H_*$. Also $H(A_i\mid R_i)=H_*+I(A_i;J\mid R_i)$. Revealing the error bit bounds the last term by $h_2(e)+e\log_2 3$ because on success $A_i=R_i$. This proves (2), with no dependence on the size of the alphabet of $A_i$.

Let $V$ be the chain sum of $b_i R_i$. The chain norm formulas, superadditivity of the cross pairing and data processing give
$$
 \begin{aligned}
 d(L,V)^2
 &\le\sum_{i,\ell} b_i b_\ell\,
 d(A_{\min(i,\ell)},R_{\min(i,\ell)})^2\\
 &=\int_0^\infty 2t\,d(A_t,R_t)^2\,dt\le18D .
 \end{aligned}                                               \tag{3}
$$
In detail, for $i\le\ell$ both $[A_i,R_\ell]$ and $[A_\ell,R_i]$ are at least $[A_i,R_i]$. The coefficient belonging to index $i$ after collecting terms is $\alpha_i^2-\alpha_{i+1}^2$. Thus by (1) there is always such a $V$ with
$$
 d(V,S)\le(1+\sqrt{18})d(L,S).                              \tag{4}
$$

## 3. Signed paths

For any signed path $U$, truncate its entropy quantile below at zero to give $L$. Then
$$
 d(U,L)^2+d(L,S)^2\le d(U,S)^2.                              \tag{5}
$$
Here and below we identify a path with its flag in distances. Take a common support of size $N$ outcomes containing the two coins. Put $c=d(U,L)$, the norm of the negative part of the quantile. As in [the chain approximation](deformation-leap.md#2-increasing-the-weights-of-a-chain), replace the successive layers on $m$ copies by independent uniform labels at their entropy increment rates. This time there is no side information $J$ and we keep the original support exactly. Choose label sizes that are powers of $N$, rounding each positive rate down with vanishing slack and total product dividing $N^m$. Correct the label tuple jointly to be uniform within this space. Complete it to the entire space by an independent uniform coordinate numbering the elements of each equal-sized cell. That last coordinate has entropy $o(m)$ since the original chain ends at the full report.

Every label prefix and the corresponding replicated report determine each other up to $o(m)$ conditional entropy, by the error-bit estimate and their matching entropies up to $o(m)$. To compare signed flags, write the chain as nonnegative successive differences of weights times prefixes, plus the lowest weight on the full report, interpreted as a signed constant quantile. That last flag is unchanged. The other terms change by $o(\sqrt m)$ in distance, so the weighted product changes by $o(\sqrt m)$ by Lipschitz continuity of the midpoint sum. Include the last extra coordinate at the lowest weight.

In these product coordinates let $C_m$ be the positive test whose weights are the negative parts of the signed weights, taken in absolute value. Use the same label prefixes to approximate $L^{(m)}$ by clipping the signed product weights at zero. The [signed product chart](deformation-leap.md#2-increasing-the-weights-of-a-chain) identifies this clipped approximant with the signed approximant summed with $C_m$. Indeed orthogonality between different coordinates and opposite weights on one coordinate give the ordinary dot product, by testing against both signs and using superadditivity. The resulting isometry takes midpoints to midpoints. Since $[S_m,C_m]\ge0$ by positivity against every positive label, superadditivity gives
$$
 [S_m,L^{(m)}]\ge [S_m,U^{(m)}]-o(m).
$$
Divide by $m$ and use the replication identity of §1 to get $[S,L]\ge [S,U]$. The quantile identity $\|U\|^2=\|L\|^2+c^2$ now gives (5).

## 4. A general finite reduction

**Theorem.** Start with any finite list of ordinary reports, let $J_0$ be their joint report, and form a flag $B$ using any finite tree of $\boxplus$ and nonnegative scalings. Let $\mathcal P$ be the images of all admissible paths on the unrestricted supports, and $\mathcal C(J_0)$ the positive paths whose reports are functions of $J_0$. There is a constant $C$ depending only on the atom probabilities of $J_0$ such that
$$
 \operatorname{dist}(B,\mathcal P)
 \le\operatorname{dist}(B,\mathcal C(J_0))
 \le C\,\operatorname{dist}(B,\mathcal P).
$$
In particular, **if a sequence of paths converges to $B$, then $B$ is exactly a positive path on the finite joint report**.

To check the extension, (O7) preserves distances to a fixed finite tree by the construction argument in §1. At each internal node use finite rounded inputs and then the Lipschitz bound for the sum to pass to the limit, inducting through the finite tree. Every positive test in §3 pairs nonnegatively with the tree by repeated superadditivity. A signed product test on fresh coordinates and its opposite both pair nonnegatively with the tree for the same reason, since they pair to zero with each leaf. Thus both pair to zero. This proves (1) and (5) with $J_0,B$ in place of $J,S$.

For $s$ atoms and least mass $p_*>0$, the majority proof works with
$$
 C_0=\max\left\{1+\frac{H(J_0)}{p_*},
 3+\log_2(1/p_*)+\log_2(\mathrm e)+\log_2 s\right\}
$$
in place of $9$ in (2). Indeed a failed majority costs at least $p_*$ in conditional entropy. Otherwise the binary error entropy is at most $H_*+e(\log_2(1/p_*)+\log_2(\mathrm e))$, and the two errors combined cost at most $H_*+2h_2(e)+2e\log_2 s$. Thus $C=1+\sqrt{2C_0}$ works by (3) and (5). Finally each fixed chain of coarsenings of $J_0$ is a closed Euclidean cone in the entropy quantile metric by (O2), after dropping repeated levels. There are only finitely many chains. Their union is closed, proving the last assertion.

## 5. The remaining three cones miss the segment

For the full two-coin report $T$ one has $[S,T]=h+\lambda$, by testing both $T$ and its opposite. Also
$$
 [S,J]=h+\lambda,\quad [S,P]=h+\lambda k,\quad [S,Q]=k+\lambda .
$$
The last two follow on the two-flag grid. For the first, superadditivity gives the lower bound. For the upper bound bin $T^{(m)}$ against $J^{(m)}$ at rate $H(T\mid J)$, with the same correction as in §1. The joint report of $J^{(m)}$ and the independent label differs from $T^{(m)}$ by $o(\sqrt m)$ in distance. Its pairing with $S_m$ is at least $[S_m,J^{(m)}]$ by superadditivity and positivity. Divide by $m$ and use replication.

Besides $P,Q$, the third nontrivial proper coarsening of $J$ is the singleton $R$ exchanged with $P$ by interchanging the two outcomes in the $Q=1$ half. Hence $\|R\boxplus\lambda Q\|=\|S\|$. Superadditivity and Cauchy–Schwarz give
$$
 [S,R]+\lambda[S,Q]\le[S,R\boxplus\lambda Q]\le\|S\|^2,
 \qquad [S,R]\le[S,P].
$$
The chain $V$ in §2 has the form $aB\boxplus bJ$, $a,b\ge0$, $B\in\{P,Q,R\}$. Write $B'=P$ for $B=R$ and $B'=B$ otherwise.

Consider the numerical Gram matrix
$$
 G=\begin{pmatrix}h&k&h\\ k&1&1\\ h&1&j\end{pmatrix},
 \qquad
 g=\det G=h/2-h^2+2hk-3k^2/2.
$$
The [four-outcome lower bound](four-point.md) and [strict upper bound](strictness.md) give $0.2022<k<0.281$ and $0.8112<h<0.8113$. Thus $g>0.014$ by monotonicity in $k$ and evaluating the lower bound at $h=0.8113$, $k=0.2022$. The leading minors are positive. Use three Euclidean vectors with Gram matrix $G$ for the following numerical calculation only.

Let $s$ be the vector representing $P+\lambda Q$ and $w$ its orthogonal projection onto the span of $B',J$ in this calculation. Thus $\|s\|=\|S\|$ and
$$
 \|s\|^2-\|w\|^2=
 \begin{cases}
  \lambda^2g/(h(j-h)),&B'=P,\\
  g/(j-1),&B'=Q .
 \end{cases}                                                 \tag{6}
$$
This is the Schur complement formula. Put $\epsilon=d(V,S)$. Since $V$ lies on a chain, the pairing difference estimate and the comparison for $R$ imply
$$
 \begin{aligned}
 \|V\|^2
 &=a[V,B]+b[V,J]\\
 &\le a[S,B']+b[S,J]+\epsilon(a\sqrt{H(B)}+b\sqrt j)\\
 &\le\|V\|(\|w\|+\sqrt2\,\epsilon).
 \end{aligned}
$$
The last line uses the numerical projection and $a^2 H(B)+b^2j\le\|V\|^2$. In particular $\|S\|\le\|w\|+(1+\sqrt2)\epsilon$, also when $V=0$. From (4)–(6),
$$
 d(U,S)\ge
 \frac{g\min\{\lambda^2/(h(j-h)),1/(j-1)\}}
 {2\|S\|(1+\sqrt2)(1+\sqrt{18})}.
$$
The point at fraction $\lambda/(1+\lambda)$ is $S/(1+\lambda)$. Scale the bound accordingly, since admissible paths are closed under positive scaling. At the midpoint $\lambda=1$ we have $h(j-h)<0.56$ and $2\|S\|<3.1$. Thus the uniform lower bound is at least
$$
 \frac{0.014}{0.56\cdot 3.1\cdot 2.42\cdot 5.25\cdot 2}>0.0003 .
$$

Each endpoint is an ordinary report. Every point strictly between them stays a positive distance from every admissible path. The proof uses only bounds on $k$, and does not determine its exact value.

