# Promoting a coordinate on the tetrahedron

[The two rational faces](tetrahedron-glue.md) · [The one-coordinate Lean theorem](../../../TetraStereo/Combinatorics/ZakharovSixSilent.lean) · [Maximality in Lean](../../../TetraStereo/Combinatorics/ZakharovSixCritical.lean)

**Lean-checked promotion.** In a tetrahedral projection with three heights, suppose two faces are rational and the other two admit primary readings in the same projective direction. One can replace a height by a rational coordinate, keeping all labels and the three old projected coordinates. This holds for any mass, including the [isolated-face case at 97 through 101](tetrahedron-glue.md#two-rational-faces-leave-only-an-isolated-face-at-97-through-101). The ratio of the two primary readings need not be rational. There is no assumption on the edges.

Consequently this case cannot occur in a counterexample chosen to **maximize the number of rational coordinates**. For a given array the conclusion is a move from three to four rational coordinates. The two remaining heights still require treatment. The distinction matters because the new array can have a larger rational row space than the old one.

We give a general argument, then an alternative proof for the isolated face that changes only the labels at its centroid. The general argument extends to several simultaneous replacements. [The common-direction theorem and its tetrahedral application](../../../TetraStereo/Combinatorics/ZakharovSixCommon.lean) are checked in Lean. The formal application uses integer affine barycentric coordinates and an injective change of coordinates making projected relation values rational on each of the two rational faces. The alternative private-centroid proof, simultaneous replacement and terminal-set extension remain written arguments.

## A common direction over the coefficient field

Let $K$ have characteristic zero. Write $P$ for the rational projected matrix including the constant row, $Y$ for $k>0$ further rows over $K$, and $V_S$ for the $K$-row space of $(P,Y)$ on a set $S$ of labels. Put $B_S=V_S\cap\mathbb Q^S$. Assume [admissibility](README.md#what-must-be-proved), in the equivalent mixed comparison formulation. A support is active if some mixed comparison on precisely those labels agrees on $P$.

Identify relations on $S$ with vectors on all labels by extension by zero. Define
$$
D_S=\ker_{\mathbb Q}(P|_S),\qquad
E_S=\{d\in D_S:b d=0\ \text{for every }b\in B_S\},\qquad
I_S=\langle YD_S\rangle_K,\qquad
A_S=\langle YE_S\rangle_K .
$$
The last two spaces are in $K^k$. A height covector $f$ kills $A_S$ exactly when $fY|_S$ belongs to the $K$-span of $B_S$, by the double annihilator identity. Write $C_S=A_S^\perp$. In particular $C_S$ is the entire dual for a rational restriction. We allow scalars in $K$ when forming $C_S$, even if no single affine correction makes $fY$ rational on $S$.

**Common direction criterion.** Choose a finite family $\mathcal C$ of sets covering every active support $J$ with $I_J=K^k$, meaning that some $S\in\mathcal C$ contains $J$. If
$$
                 0\ne f\in\bigcap_{S\in\mathcal C} C_S ,
$$
there is an admissible replacement with one more rational coordinate and $k-1$ remaining heights.

**Proof.** Discard the sets with $I_S\ne K^k$. They cannot contain any of the supports requiring coverage. Put $W=\sum_{S\in\mathcal C}E_S$ for the remaining family. Then $fY$ kills $W$. For each remaining $S$, some $d\in D_S$ has $fYd\ne0$, hence $d\notin W$. This is precisely the hypothesis of
[exchange_of_span](../../../TetraStereo/Combinatorics/ZakharovSixSilent.lean).
Indeed $E_S$ is the subspace of locally undetectable relations. A rational row of $V_S$ gives a height test on $D_S$ by dropping its projected part. Conversely, a height test with rational values on $D_S$ extends there to a rational row on $S$. Its difference from the original test kills $D_S$, so belongs to the projected row space over $K$.

For a direct description, choose a rational row $r$ killing $W$ and nonzero on each $D_S$. These are finitely many proper subspaces to avoid in $W^\perp$. Then $r|_S\in B_S$ and it uses a nonzero height covector there. On the relations that survive $r$, the old height images on $S$ therefore lie in a proper hyperplane. Every active support that originally had smaller image still has smaller image. A single projection to $k-1$ heights can be made injective on each of these finitely many proper subspaces by taking its kernel outside their union. Thus on each surviving support the old height readings are recovered modulo the new base. This is the [common quotient argument](../../../TetraStereo/Combinatorics/ZakharovSixQuotientLine.lean). $\square$

If the retained family is nonempty, $r$ is independent of the rows of $P$ because it is nonzero on some $D_S$. If the family is empty the same argument works with arbitrary $r$. In a maximum with $N>L(6)$ and six coordinates in total one can take a row separating a comparison that survives $P$, as in [projected_comparison](../../../TetraStereo/Combinatorics/ZakharovSixSpan.lean).

## Application to two rational faces

On $3\Delta_3$ the four nonnegative integral coordinates sum to three. Every projected comparison mean is integral by its signed representation, so at least one coordinate is zero there. Positivity puts the entire support on the corresponding face. This proves the required cover, even when the mean itself is absent.

Let $A,B,C,D$ denote the faces. On $A,B$ suppose there are rational rows
$$
s_A=f_A Y+\psi_A(P),\qquad s_B=f_B Y+\psi_B(P)
$$
with nonzero proportional height covectors $f_A,f_B$ and separate affine corrections. Then $f_A$ lies in both $C_A$ and $C_B$. If $C,D$ are rational it belongs to $C_C,C_D$ as well. The common direction criterion applies immediately. More generally it suffices that both remaining coefficient spaces contain $f_A$.

Together with the [distinct-direction construction](tetrahedron-glue.md#reducing-to-terminal-restrictions), this handles the two active nonterminal faces with two rational neighbors at maximal rational rank. In the distinct-direction case the cited written construction gives a rational lift outright. In the coincident case the criterion contradicts the larger-rank exclusion in the definition of [Peak](../../../TetraStereo/Combinatorics/ZakharovSixCritical.lean).

## Changing only the private centroid

Here is a more local conclusion under the previous [isolated-face hypotheses](tetrahedron-glue.md#two-rational-faces-leave-only-an-isolated-face-at-97-through-101). A label of $C$ is private if it lies on none of the other faces. Its only possible position is the centroid of $C$.

**Extension lemma.** Let $r$ be a row of the whole array, rational outside the private labels of one set $C$. Suppose $r|_C\in K B_C$. Here $K B_C$ denotes the $K$-linear span. Assume the projected comparisons are covered by $C$ and sets disjoint from its private labels. If $r$ is a height coordinate in some frame, possibly with a projected affine correction, it can be made rational by changing only that coordinate on the private labels. Every covering set retains its original row space.

Indeed choose a rational basis of $B_C$ and solve for a row in that basis agreeing with $r$ on the nonprivate labels of $C$. These equations have rational coefficients and rational right sides. The original $r|_C$ gives a solution over $K$. Require also a nonzero minor retaining the old rank on $C$ when the old row is replaced. The minor can be chosen at the original solution. Parametrize the rational linear system by Gaussian elimination. The minor is a nonzero polynomial in the free parameters since it is nonzero at the witness. A rational choice exists because $\mathbb Q$ is infinite. All replacement rows on $C$ still belong to $V_C$, and rank equality gives equality of row spaces. Other covering sets have not changed. Equality of row spaces persists on subsets, so the array is admissible. $\square$

For the isolated face, take the following inputs from the written argument. $C$ is rational, its edges have mass at most nine and its boundary sites at most four. The same $f$ reads rationally after separate affine corrections on $A,B,D$. Each inner line on $A,B$ has mass at most eighteen. The site cap is nine, the line cap is $X=L(4)$, and $N\ge97$, $4X<N$. The next count uses only these inputs.

Index vertices by the opposite faces. Let $b_{ij}$ count the site $2e_i+e_j$, $d_i$ the centroid of face $i$, and $T_{ij}$ the line $p_j=1$ on face $i$. Two partitions of the twenty sites give
$$
\begin{aligned}
 N={}&|A\cap B|+|C\cap D|+T_{AB}+T_{BA}+T_{DC}
       +b_{BD}+b_{AD}+d_C\\
 \le{}& |A\cap B|+62+X,\\[2mm]
 N={}&|B\cap D|+|A\cap C|+T_{AC}+T_{BD}
       +b_{DA}+b_{AB}+b_{BA}+b_{CB}+d_C+d_D\\
 \le{}& |B\cap D|+84 .
\end{aligned}
$$
In the first partition the two separate edge sites lie on $C$. In the second the first three separate edge sites lie on $C$. Thus $|A\cap B|\ge11$, $|B\cap D|\ge13$, and by symmetry $|A\cap D|\ge13$. Each of these edges has at least two occupied positions.

Reduce the three affine corrections modulo $\mathbb Q$. They agree at the occupied positions of each shared edge and hence along the entire edge, since the positions are rational. Thus they predict consistent values in $K/\mathbb Q$ at all four vertices. Lift these four values to $K$ and interpolate one affine function $\psi$. Then $r=fY+\psi(P)$ is rational on $A\cup B\cup D$. On $C$ it belongs to $K B_C$ by rationality of $C$. Apply the extension lemma. The resulting rational coordinate is independent of $P$ because it still gives the gain on $A$. This proof keeps all boundary labels and even their original heights in the chosen frame.

## Several coordinates at once

There is a quantitative form of the criterion. Fix $1\le m\le k$. Take a family $\mathcal C$ covering the active $J$ with $\dim_K I_J>k-m$. Write $W=\sum_{S\in\mathcal C}E_S$ and
$$
 r_S=\dim_K I_S,\qquad
 q_S=\dim_{\mathbb Q}\big(D_S/(D_S\cap W)\big).
$$

**Simultaneous replacement.** If $r_S-q_S\le k-m$ for every $S\in\mathcal C$, then one can insert $m$ rational rows and leave $k-m$ field heights. All original evaluation rows on every parent survive in the new row space. If any parent has $r_S=k$, the new rational rows are independent modulo $P$.

**Proof.** The restrictions of $W^\perp$ to $D_S$ have dimension $q_S$ by extension of functionals on the quotient. Choose $m$ rational rows in $W^\perp$ attaining rank $\min(m,q_S)$ there for all $S$ simultaneously. For each $S$ a minor of that size is a nonzero polynomial on the parameter space, and the finite product stays nonzero. Denote the matrix of chosen rows by $R$.

Each row of $R|_S$ is in $B_S$ because it kills $E_S$. Hence on $D_S$ the new rows factor through $Y$ by a $K$-linear map on $I_S$. Its rank there is $\min(m,q_S)$, since the evaluations on a rational basis of $D_S$ are rational and $YD_S$ spans $I_S$. The image under $Y$ of the relations surviving $R$ therefore spans a space of dimension at most
$$
                    r_S-\min(m,q_S)\le k-m .
$$
Choose one linear map $K^k\to K^{k-m}$ injective on each such space, and also on the original $I_J$ of the active supports of dimension at most $k-m$. This again requires only finitely many nonzero minors. On each parent every relation over $K$ killing the new rows, the projection and the retained heights kills the old heights. Here the kernel of the rational matrix $(P,R)$ over $K$ is spanned by its rational kernel. Taking annihilators proves row retention. The same argument applies on the smaller active supports. At full height rank the inequality gives $q_S\ge m$, proving independence. $\square$

For a family consisting entirely of full-height parents, the inequality is **necessary** for preserving their whole row spaces with $m$ new rational rows and $k-m$ remaining heights. Each old space already has dimension equal to the projected row rank plus $k$. Retention thus implies equality, so every new rational row kills $W$. On each parent these rows must contribute $m$ dimensions over the projection, hence $q_S\ge m$.

A sufficient condition for the inequality is $\dim_K\langle YW\rangle_K\le k-m$. Indeed adjoining $q_S$ lifts of a quotient basis to $D_S\cap W$ spans $D_S$. This applies whenever the $C_S$ share $m$ independent covectors. In particular, if the joint image has dimension at most one and $k\ge2$, take $m=k-1$ and apply the [one-height specialization](../../../TetraStereo/Combinatorics/ZakharovSixDirections.lean) to finish rational descent.

## At most one more terminal set than heights

Suppose **all** active supports are covered by at most $k+1$ terminal sets, with $k\ge2$. Terminality means $\dim_K V_S-\dim_{\mathbb Q} B_S\le1$. At maximal rational rank this is impossible for an admissible array with $N>L(h+k)$, where $h$ is the dimension of the old rational projection.

To see this, first observe that
$$
 \dim_K A_J=\dim_K V_J-\dim_{\mathbb Q}B_J .
$$
Indeed the kernel of $Y$ on $K D_J$ lies in $K E_J$, since every rational row in $B_J$ is a combination of the projected rows and heights. Subtract the rank of $Y$ on $K E_J$ from its rank on $K D_J$. The difference is $\dim_{\mathbb Q}D_J-\dim_{\mathbb Q}E_J$, the gain of $B_J$ over the projection. This gives the identity.

The nonzero $A_S$ are thus lines. If their span is proper, the common direction criterion increases the number of rational coordinates. Otherwise choose $k$ independent lines as axes. At most one additional line remains. Diagonal scaling makes the nonzero coordinates of a generator of that line all one. In this frame, every $A_J$ for $J\subseteq S$ is rational since $E_J\subseteq E_S$ and therefore $A_J$ is either zero or $A_S$.

Seek a rational height matrix $Y'$ with $Y'E_J\subseteq A_J$ and rank at least $r_J$ on $D_J$, for every such $J$. These are rational linear conditions and nonvanishing minors witnessed by $Y$ in the chosen frame. Rational parameters exist by the same polynomial argument as above. The rank difference between $Y'$ on $D_J$ and $E_J$ is at least $r_J-\dim_K A_J$, already the dimension of $D_J/E_J$. Thus the kernel on $D_J$ is contained in $E_J$. A mixed comparison surviving the rational replacement would agree on all the old rational rows on its support, contradicting admissibility.

In particular the four-terminal-face case on the tetrahedron is excluded at maximal rational rank, with no lower bound on the number of labels along any edge. If the four face planes have a common line, promotion suffices. Otherwise the frame argument gives a rational lift.

## What remains

For the one-coordinate argument the relevant obstruction is a parent with $D_S\subseteq W$. The [formal maximality theorem](../../../TetraStereo/Combinatorics/ZakharovSixCritical.lean) requires such a parent for every proposed cover. In particular a cover by full-height parents at maximal rational rank must have $\langle YW\rangle_K=K^k$. The argument here does not rule out such covers in general. The remaining tetrahedral arrangements and the rank-four case with two residual heights still need a construction or contradiction.
