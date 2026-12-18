# Changing several height directions to gain a rational coordinate

[Dimension-six descent](README.md) · [Common directions](centroid.md#a-common-direction-over-the-coefficient-field) · [Extremal criterion](../../../TetraStereo/Combinatorics/ZakharovSixCritical.lean#L49-L55)

**Written proof awaiting Lean formalization.** At maximal rational projection rank, every nonzero quotient of the height space must contain certain vectors independent over the rationals but dependent over the coefficient field. They come from an intersection of sums of relation spaces. The test applies to all three branches of [Critical](../../../TetraStereo/Combinatorics/ZakharovSixCritical.lean#L80-L85). The [seventeen-label calculation](#seventeen-labels) shows why these necessary conditions alone do not settle the existence question.

## The test on a quotient

Let $K$ be a field of characteristic zero. Write $P$ for the matrix of $h$ rational coordinates together with a constant row on $n$ labels, and $Y$ for $k\ge1$ height rows over $K$. Assume the array is [admissible](README.md#what-must-be-proved). On every mixed comparison with exact positive support $S$, some rational-valued affine reading of the array on $S$ distinguishes the positive mean from the signed integral expression. Call $S$ active if such a comparison agrees on $P$. Use **all active supports**, including proper subsets of other active supports.

Following the [local relation notation](centroid.md#a-common-direction-over-the-coefficient-field), put
$$
\begin{aligned}
 B_S &= \operatorname{row}_K((P,Y)|_S)\cap\mathbb Q^S,\\
 D_S &= \ker_{\mathbb Q}(P|_S),\\
 E_S &= \{d\in D_S : b d=0 \text{ for every }b\in B_S\},\\
 I_S &= \langle YD_S\rangle_K,\qquad A_S=\langle YE_S\rangle_K.
\end{aligned}
$$
Here $(P,Y)$ stacks the two matrices. Relation vectors are extended by zero outside $S$. Thus $D_S,E_S\subseteq\mathbb Q^n$, whereas $A_S\subseteq I_S\subseteq K^k$. The space $E_S$ is the space of relations invisible to all local rational readings. It is the summand for $S$ in the [joint span test](../../../TetraStereo/Combinatorics/ZakharovSixSilent.lean#L19-L22).

For a proper $K$-linear subspace $V<K^k$ let $\pi_V$ be the quotient map. Define
$$
 W_z=\sum_{S:\ z\notin A_S} E_S,\qquad
 L(V)=\bigcap_{z\notin V}W_z,\qquad
 B_V^{\rm quot}=\pi_V Y(L(V)).
$$
Both operations on the relation spaces are over $\mathbb Q$. The last image is a rational vector subspace of $K^k/V$. There are only finitely many different $W_z$ because there are finitely many supports.

For fixed $V$ there is a finite way to form $L(V)$. Take all intersections $H$ of spaces $A_S$, allowing $K^k$ as the empty intersection. Keep only those $H$ minimal under inclusion among the ones not contained in $V$. Then
$$
             L(V)=\bigcap_H\ \sum_{S:\ H\not\subseteq A_S} E_S.
$$
Indeed for $z\notin V$ intersect all $A_S$ containing $z$. This intersection contains a retained $H$, whose displayed sum is contained in $W_z$. Conversely, in a retained $H$ choose a vector outside $V$. It cannot lie in any $A_S$ failing to contain $H$, since intersecting with such an $A_S$ would contradict minimality. Its $W_z$ equals the displayed sum.

**Theorem.** If the configuration has maximal rational rank in the sense that there is no admissible array of size $n$ with $h+1$ rational coordinates and $k-1$ heights over $K$, then for every proper $V$,
$$
 \boxed{\dim_{\mathbb Q} B_V^{\rm quot}
        > \dim_K\langle B_V^{\rm quot}\rangle_K \ge 1.} \tag{1}
$$
In Lean the relevant maximality assumption is the field `higher` of [Peak](../../../TetraStereo/Combinatorics/ZakharovSixCritical.lean#L49-L55), with final index $k-1$. No bound on $n$ is needed for this implication. If the two dimensions agree at even one $V$, the construction below keeps $P$ and gains a rational row. In particular, for a quotient of dimension one the image must contain two nonzero elements with irrational ratio.

## Preserving the local tests

For a rational space $D\subseteq\mathbb Q^n$ write $D_K$ for its span over $K$. Extending a rational basis preserves its rank because rank is detected by minors. Set $r_S=\dim_K I_S$ and $a_S=\dim_K A_S$. The [local rank identity](centroid.md#at-most-one-more-terminal-set-than-heights) is
$$
                r_S-a_S=\dim_{\mathbb Q} D_S-\dim_{\mathbb Q} E_S. \tag{2}
$$
Indeed $(E_S)_K$ is the joint kernel in $(D_S)_K$ of a rational basis of $B_S$, since the equations defining this kernel are rational. Each basis row is a $K$-linear combination of the rows of $P$ and $Y$ on $S$. Every element of $(D_S)_K$ killed by $Y$ is therefore in $(E_S)_K$. The restrictions of $Y$ to the two spaces have the same kernel. Subtracting their rank-nullity identities proves (2).

It suffices to find $Y'$ over $K$ such that on every active $S$,
$$
          Y'((E_S)_K)\subseteq A_S,\qquad
          \operatorname{rank}_K(Y'|_{(D_S)_K})\ge r_S. \tag{3}
$$
In fact the induced map
$$
 (D_S)_K/(E_S)_K\longrightarrow
        Y'((D_S)_K)/Y'((E_S)_K)
$$
is surjective. Its target has dimension at least $r_S-a_S$ by (3), the full dimension of its source by (2). Thus it is injective. In particular the kernel of $Y'$ on $(D_S)_K$ lies in $(E_S)_K$. All the old rows in $B_S$ vanish on this kernel, so they belong to the row space of $(P,Y')|_S$ by the annihilator identity. They still take their original rational values and still separate all comparisons on that support. Any other mixed comparison is separated by $P$ itself.

For the rank condition in (3), fix one $r_S$-minor nonzero at $Y$ using a rational basis of $D_S$. Take the constant one for rank zero. The product of these minors is a polynomial nonzero at $Y$.

## The perturbation

Assume equality of the two dimensions in (1) for some proper $V$, including the possibility that both are zero. Choose $z_1,\ldots,z_m\notin V$ representing the distinct spaces $W_z$. A rational basis of $B_V^{\rm quot}$ is linearly independent over $K$ by equality of dimensions. Extend it to a field basis of $K^k/V$. Choose a covector in these coordinates with rational coefficients that is nonzero on every $\pi_V z_i$. The excluded sets are finitely many proper rational linear subspaces of the rational coefficient space, since each projected vector has a nonzero coordinate. Pull the covector back to $u$ on $K^k$. Thus
$$
 u(V)=0,\qquad u z_i\ne0\text{ for all }i,\qquad uY(L(V))\subseteq\mathbb Q.
$$

Vary the heights by rank-one maps
$$
 Y'=Y+\sum_{i=1}^m z_i\lambda_i,\qquad
 \lambda_i\in ((W_{z_i})_K)^\perp\subseteq(K^n)^*.
$$
For each $S$ and each summand, either $z_i\in A_S$ or $E_S\subseteq W_{z_i}$. In the latter case $\lambda_i$ vanishes on $E_S$. Consequently every perturbation satisfies the first part of (3). The second part holds at the zero perturbation.

The attainable rows $uY'$ form exactly the affine space
$$
 \{uY'\mid Y'\text{ as above}\}=uY + \sum_i ((W_{z_i})_K)^\perp
    = uY + (L(V)_K)^\perp. \tag{4}
$$
The first equality uses $u z_i\ne0$ for every $i$. The second uses finite-dimensional annihilator duality and the fact that extension of scalars commutes with finite intersections of rational subspaces, as one sees by stacking rational equations. A row in (4) is specified by its prescribed values on a rational basis of $L(V)$ and free values on a complementary rational basis. All prescribed values are rational.

To keep the rank minors, choose a $K$-linear right inverse for the surjection
$$
 (\lambda_i)_i\longmapsto\sum_i (u z_i)\lambda_i
             \quad\text{onto } (L(V)_K)^\perp.
$$
For a candidate row $r$ in (4), apply this inverse to $r-uY$. At $r=uY$ it gives the zero perturbation. The product of the minors in (3) is therefore a nonzero polynomial over $K$ in the free values of $r$. Some rational choice leaves it nonzero, since a nonzero polynomial over a field cannot vanish on a full grid from an infinite subfield. This also covers the case of no free values. Now $uY'=r$ is rational and (3) holds. Complete $u$ to a field basis of the height dual. In these coordinates the array is admissible with one more rational coordinate and $k-1$ remaining heights, contradicting maximality. Since a rational spanning family always has at least the size of a field basis of its span, failure of equality gives the strict inequality in (1). A zero field span would force both dimensions to be zero. $\square$

## Consequences for the sizes of the relation spaces

Start with $V_0=0$ and put
$$
 V_{j+1}=V_j+\langle YL(V_j)\rangle_K
 \qquad\text{while }V_j\ne K^k.
$$
By (1) the steps are strict, so $V_b=K^k$ for some $1\le b\le k$. Write $d_j=\dim_K V_{j+1}-\dim_K V_j$. The spaces $L(V_j)$ are nested increasingly because the intersection has fewer terms as $V_j$ grows. The image $YL(V_{j-1})$ lies in $V_j$ and, for $j\ge1$, in $YL(V_j)$. Thus the dimension gained over $\mathbb Q$ at step $j$ is at least the dimension of $\pi_{V_j}YL(V_j)$, which is at least $d_j+1$. At the first step measure the gain from zero. Summing gives
$$
 \dim_{\mathbb Q}Y\left(\sum_S E_S\right)
 \ \ge\ \dim_{\mathbb Q}YL(V_{b-1})
 \ \ge\ k+b. \tag{5}
$$
In particular, if each step adds just one field dimension, at least $2k$ rationally independent height images are needed.

There is also a restriction on where the relations can live. Write $\operatorname{supp}E_S$ for the union of the supports of its vectors and put
$$
 R(V)=\left\{a:\bigcap_{S:\ a\in\operatorname{supp} E_S} A_S\subseteq V\right\},
$$
taking an empty intersection to be $K^k$. If $a\notin R(V)$, choose $z\notin V$ belonging to every $A_S$ in this intersection. Every term in $W_z$ vanishes at $a$, so $L(V)\subseteq D_{R(V)}$. Consequently
$$
 |R(V)|-\operatorname{rank}_{\mathbb Q}(P|_{R(V)})
 \ \ge\ \dim_{\mathbb Q} B_V^{\rm quot}\ \ge\ 2.
$$
At $V=0$ and two heights, a label in $R(0)$ must belong to the support of a silent space with zero height image or to supports with at least two distinct height lines.

## Seventeen labels

Use the [algebraic configuration](switch.md#the-algebraic-configuration) over $K=\mathbb Q(s)$ with $s^2=-3$. Use $e_j$ for the positive-height label indicator minus the negative-height label indicator at $q_j$, so $Y e_j=u_j$. In the ordered rational basis
$$
                 (1,0),\ (s,0),\ (0,1),\ (0,s)
$$
the four **columns** $u_1=(s,-1),u_2=(1,s),u_3=(1,-1),u_4=(1,1)$ give
$$
 \begin{pmatrix}
 0&1&1&1\\
 1&0&0&0\\
 -1&0&-1&1\\
 0&1&0&0
 \end{pmatrix}
 \qquad\text{with determinant }-2.
$$
Thus $Y$ maps $U=\langle e_1,e_2,e_3,e_4\rangle_{\mathbb Q}$ isomorphically onto $K^2$ as a rational space.

Each of the four active facets $J_i$ has precisely [one rational gain](ratio-example.md#the-actual-differences), represented by $\ell_iY$ on projected relations. The three $u_j$ for $j\ne i$ are rationally independent, so two field-independent rational readings would inject their rational span into $\mathbb Q^2$. Any proportional rational reading is a rational multiple of the first since its value on a suitable $u_j$ is rational and $\ell_i u_j=\pm1$. The kernel of this sign row on the three incident pairs therefore gives a two-dimensional rational subspace $U_i\subseteq E_{J_i}\cap U$. Its image spans $\ker \ell_i$ over $K$. Hence $A_{J_i}=\ker \ell_i$.

For a direct check, the following rows give ordered bases for the $U_i$ in $e_1,e_2,e_3,e_4$ coordinates.

| Facet | First vector | Second vector |
|---|---|---|
| 1 | $(0,-1,1,0)$ | $(0,-1,0,1)$ |
| 2 | $(-1,0,1,0)$ | $(1,0,0,1)$ |
| 3 | $(1,1,0,0)$ | $(-1,0,0,1)$ |
| 4 | $(-1,1,0,0)$ | $(1,0,1,0)$ |

Stacking the two rows for facet $i$ above those for $j$ gives determinants $-2,2,-2,2,-2,2$ in pair order $12,13,14,23,24,34$. Thus any two $U_i$ sum to $U$. Since the four field lines $\ker\ell_i$ are distinct, every nonzero $z$ is missing from at least three. Hence $U\subseteq W_z$ for every nonzero $z$, even with all other active supports included. It follows that $YL(V)=K^2$ for every proper $V$. The two dimensions in (1) are $4,2$ for $V=0$ and $2,1$ for any line $V$.

The configuration therefore passes every test in (1), yet it has a [binary replacement](ratio-example.md#two-more-tests-and-an-escape). These tests alone do not characterize maximality. The example has seventeen labels, far below the threshold of 97 for a possible six-dimensional exception.

## Related methods and scope

The [Gaussian column calculation](https://github.com/graviterra/mathematics/blob/af8beb815ae5986d55eb694288ff337e45ade589/preprints/gaussian-flags/absolute-filtration/COLUMNS.md#L5-L19) uses projection modulo a subspace to bound ranks. The chemistry formalizations give a [linearized image calculation](../../../TetraStereo/Combinatorics/UniversalMolClarSixRankJacobian.lean#L39-L59) and [augmentation of independent control sets](../../../TetraStereo/Combinatorics/UniversalMolClarSixRankBasis.lean#L34-L65). They motivated the use of a sum of elementary changes and a growing sequence of subspaces. The proof here uses only finite-dimensional linear algebra and polynomial nonvanishing. The separate [finite-field selection obstructions](https://github.com/graviterra/mathematics/blob/af8beb815ae5986d55eb694288ff337e45ade589/preprints/hollow-selection/2026-12-15/README.md#L11-L22) allow the dimension to vary, so they give no counterexample in dimension six.

The [exposed-support argument](../../../TetraStereo/Combinatorics/ZakharovSixExposure.lean#L58-L77) seeks one direction to discard after appending a rational row. Here several directions can change at once before the new rational row is selected. What remains is to prove that some admissible competitor at the extremal size admits a promotion or to exclude the class by a different argument.
