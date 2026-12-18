# Moving rank at every scale

The [mean gap](GAP.md) is conclusive for the signed model. The following separate test locates matrix entries that a low-error trial would have to use. It is also a deterministic estimate for a single commutator, without the seven-line incidence inequality.

Use the relabelled copies and notation of [the two-grid calculation](../four-frames/SHIFT12.md). In a simultaneous splitting the scores are $a,b,c$. The shear $X$ adds the second binary point to the first, $Y$ adds the third to the second, $Z=XYXY$ adds the third to the first. The shear $Z$ decreases $a$ weakly and fixes $b$. For any cell test $i$, let $[Z]_i$ retain the diagonal blocks for that test. Put

$$
M=Z[Z]_a.
$$

Here the subscript $a$ means exact score. In terms of the opposite splittings of the two positive flags with their common negative flag, $M=\sum_t E'_t E_t$, since $E'_t=ZE_t Z$. This removes the choice of a shear between copies from the formula for the transport.

Take two independently shifted grids of width $w>0$, with cell labels $i$ on $a$ and $j$ on $a+b$. Choose $0<\lambda<1$. Let $R$ be any rational matrix decreasing $a$ weakly and preserving exact $b$. It must agree with $M$ on the band of entries

$$
\lambda w < a_{\rm source}-a_{\rm target}<w.
$$

It is otherwise unrestricted within these triangular constraints. It is chosen before drawing the shifts. Write $\rho$ for normalized matrix rank, $D_X$ for the maximum of the two squared total errors of $X$ and $Q(w)=\Pr(|a-c|>w)$ for the frame law. Then

$$
\rho(R)\ge Q(w)/16-\lambda-2\sqrt{D_X}/w.
$$

This inequality can be applied to the matrix supported just on that band, or to a completion with lower rank.

## Proof

Write $A=[Z]_i$ and $B=[Z]_j$. Since $Z$ is triangular for the two tests, diagonal extraction preserves products of such triangular matrices and does not increase their rank. In particular $[Z]_a$ is an involution. It preserves both test labels, so

$$
[A-B][Z]_a=[M]_i-[M]_j
$$

with no change in rank. For a source column outside the first $\lambda w$ of both cells, the difference of the extractions is identical for $R$ and $M$. Indeed a decrease of at least $w$ changes both labels, a decrease of at most $\lambda w$ changes neither, and the matrices agree in between. The excluded fraction has expectation at most $2\lambda$, with endpoint coincidences of probability zero. This gives $\mathbb E\rho(A-B)\le2\rho(R)+2\lambda$.

The [finite rank theorem](lean/TetraStereo/Combinatorics/ScaleRank.lean#L376) proves the underlying pointwise bound. In particular it shows

$$
\rho(Z-A)\le4\rho(A-B)+8\rho(X-[X]_j).
$$

The proof uses invertibility of $Z+A$. On its $i$-diagonal it is twice the involution $A$. Moving the commutator past the two factors $XY$ costs two copies of the commutator with $X$, since $Y$ commutes with $A$. One compares $A$ to $B$ and uses triangular extraction on the commutator of $[X]_j$ with $Z$.

Filter the kernel of $Z-A$ by the first positive upper cuts at grid boundaries. Within this kernel membership of a cut implies membership of its inverse image under $Z$, because $A$ preserves the cut. Counting new dimensions at each step gives the [movement bound](../four-frames/CONDITIONAL.md#1-restricting-rank-to-a-total-score-event) with the whole space as event. The lost fraction is at least $\Pr(i(a)>i(c))\ge Q(w)/2$ by the independent equal score laws. The [two-sign rectangle estimate](../four-frames/SHIFT12.md#1-moving-the-second-grid) gives $\mathbb E\rho(X-[X]_j)\le 2\sqrt{D_X}/w$. Combining proves the claim.

For instance, if $Q(w)\ge5/8$, $\lambda=1/64$ and $w\ge256\sqrt{D_X}$, at least $1/64$ of the ambient rank is necessary in every such completion. Only the finite matrix and cut argument is formalized here. The grid averaging and identification of movement with the frame law are written steps.
