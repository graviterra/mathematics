# Protecting a direction before gluing the other readings

[Formal ledger](FORMALIZATION.md) · [Quotient proof](../../../TetraStereo/Combinatorics/ZakharovSixDirectional.lean) · [Linear test](../../../TetraStereo/Combinatorics/ZakharovSixExposure.lean) · [Molecular cycle theorem applied to dimension six](WithSwitching.lean)

**Lean result.** For any prescribed nonzero subspace of the height space, one can drop a line in it if every surviving comparison either has a separating reading that ignores the subspace or comes from a support whose height images miss some part of the subspace. This reduces the collection of comparisons to glue in the [four-direction example](#a-cycle-of-four-directions) below. For other arrays it can introduce lower-rank supports. The choice of subspace matters.

**What remains.** For each possible extremal array one still needs to produce a successful choice of subspace and replacement, or exclude the array by another argument. Neither the example nor the theorem establishes that choice for every array of size $L(6)+1$.

## What the other projects contributed

| Source | Transfer to the present problem |
|---|---|
| [Molecular frame closure](../../../TetraStereo/Combinatorics/UniversalPathLoop.lean#L60) and [pair switching](../../../validation/ring-chronology/AlkeneNetworkSwitching.lean#L45) | Multiply the transition factors on retained overlaps. The [Lean wrapper](WithSwitching.lean#L23) directly invokes the former theorem with the group of nonzero rational scalars. A separate [written test](affine-switches.md) allows permutations inside a site. |
| [Hollow selection and coloring](https://github.com/graviterra/mathematics/blob/7d6dba161665e5fdfc303938e7ca952d15c2d297/preprints/hollow-selection/2026-12-15/README.md) | Ask how large a group of labels can be before it must contain an obstruction. Here the answer follows from compression and dimension five, with no assumption that small tests assemble globally. |
| [Projection of column spaces](https://github.com/graviterra/mathematics/blob/7d6dba161665e5fdfc303938e7ca952d15c2d297/preprints/gaussian-flags/absolute-filtration/COLUMNS.md) and [image of the chemistry Jacobian](../../../TetraStereo/Combinatorics/UniversalMolClarSixRankJacobian.lean#L39) | The [perturbation argument](perturbation.md) varies several height directions together and forces a rational rank excess in every nonzero quotient at a maximum. Its rank calculation is a written proof. |
| [Nine-point prism](https://github.com/graviterra/mathematics/blob/7d6dba161665e5fdfc303938e7ca952d15c2d297/preprints/zakharov/reflections-2026-12-16/plane/PRISM.md) | The [mixed proof](mixed-prism.md) allows the gaps to vary independently in the $p-1$ summands. It gives a rational replacement for aligned full prism fibers, with a common coordinate frame still required. |

A related calculation in the Erdős research archive, **round 65 on cocircuit survival**, emphasizes testing whether retained relations regenerate a deleted row. The relevant quotient here is by the sum of the silent spaces of the retained parents. Its ground set consists of rational affine relations on labels. No Erdős estimate is assumed in the proof.

## The local test

Use the [comparison notation](exchange-criterion.md#one-new-coordinate) with a rational base $X$, heights $Y$ over a field $K$ of characteristic zero, and an admissible array. Write
$$
 D_S=\{d\in\mathbb Q^n:\operatorname{supp}d\subseteq S,\ \sum_i d_i=0,\ Xd=0\},
 \qquad I_S=\langle YD_S\rangle_K.
$$
A detector for $d$ on $S$ is a field covector $g$ with $gY(D_S)\subseteq\mathbb Q$ and $gYd\ne0$. It works after quotienting by $V$ if $g(V)=0$.

Fix $0\ne V\le K^k$. A mixed comparison with difference $d$ and exact positive support $S$ is **exposed to $V$** when

1. $Xd=0$,
2. $V\subseteq I_S$,
3. no detector for $d$ on $S$ vanishes on $V$.

For $V=K^k$ this is exactly the full-height test. For a line, the second condition is automatic from the other two and admissibility. Indeed if a nonzero $v$ on that line lies outside $I_S$, adjust a detector by a multiple of a normal to $I_S$ to kill $v$. An exposed comparison for a higher-dimensional $V$ need not be exposed to each line inside it.

### Removing one line

Suppose no comparison is exposed to $V$. For each of the finitely many supports where $V\not\subseteq I_S$, fix a normal $a_S$ to $I_S$ nonzero somewhere on $V$. Choose $0\ne v\in V$ such that all $a_S(v)\ne0$. In these cases any old detector $g$ can be replaced by
$$
                  g-\frac{g(v)}{a_S(v)}a_S.
$$
The evaluations on $YD_S$ are unchanged. On the other supports a detector already kills $V$ for each surviving comparison. All chosen detectors now factor through the same quotient by $Kv$, proving [compression](../../../TetraStereo/Combinatorics/ZakharovSixDirectional.lean#L69).

Consequently at a [maximum rational rank](../../../TetraStereo/Combinatorics/ZakharovSixCritical.lean#L49), **every rational row $r$ and every nonzero $V$** leave an exposed comparison on $(X,r)$. Otherwise compression after adjoining $r$ raises that rank. No affine dependence of $r$ on the old coordinates is needed.

There is also a restriction on sublists, independently of maximal rank. In dimension six, if more than $L(5)$ labels had no exposed comparison for some $V$, compressing that sublist would contradict the dimension-five bound over the prime limit field. If $n>L(6)$, then $2L(5)\le L(6)<n$, so [every sublist of at least half the labels](WithFive.lean#L44) contains an exposed comparison for each $V$. The comparison may depend on both choices. In set language, any deletion that hits every exposed support for one fixed $V$ costs at least $n-L(5)$ labels. This concerns the original base, before adding a row.

### Two ways to gain a rational row

Adjoining $r$ only shrinks $D_S$. A comparison exposed after adjoining $r$ was already exposed before it. This observation allows two different constructions.

**Joint linear test.** Take any cover of the exposed comparisons by parent sets $S$. Write $E_S$ for the relations in $D_S$ with no detector, $E_S^V$ for those with no detector vanishing on $V$, and $W=\sum_S E_S$. If
$$
                         E_S^V\not\subseteq W
                \qquad\text{for each retained parent},
$$
choose a rational functional $r$ on the quotient by $W$ nonzero on one witness per parent. The [double annihilator lemma](../../../TetraStereo/Combinatorics/ZakharovSixSilent.lean#L35) realizes its restriction to $D_S$ as $g_SY$. The witness forces $g_S(V)\ne0$. Hence $Y(D_S\cap\ker r)$ is in a hyperplane missing part of $V$. This also holds on all subsets, and the [exchange theorem](../../../TetraStereo/Combinatorics/ZakharovSixExposure.lean#L59) applies. The condition remains sufficient when multiple different parents contain the same comparison.

**Cycle test.** Assign rational label values $b_a$ to each retained patch $S_a$. For a comparison assigned to $a$, require either $b_ad\ne0$ or $b_a|_{D_S}=fY|_{D_S}$ with $f(V)\ne0$, where $S$ is the support of the comparison. On each overlap require $b_a=g_{ac}b_c$ for a rational nonzero factor $g_{ac}$. Every closed walk must have product one, using inverse factors backwards. By [path closure](../../../TetraStereo/Combinatorics/UniversalPathLoop.lean#L60) one can choose nonzero scalars $T_c=T_ag_{ac}$ throughout each component. The rows $T_ab_a$ agree on all retained overlaps. They define one rational row. In the first case the comparison is eliminated immediately. In the second case the surviving image misses part of $V$ as before. This proves [exchange by switching](WithSwitching.lean#L50). For two heights, [one-height descent](../../../TetraStereo/Combinatorics/ZakharovSixDirections.lean#L84) then gives [the bound $n\le L(6)$](WithSwitching.lean#L74).

The factor on an overlap with two identically zero restrictions may be chosen freely. If only one restriction vanishes, the test fails. For fixed local rows with proportional restrictions, it suffices to check the forced factors on a spanning forest and its chords. This is the step where protecting a patch can remove an inconsistent cycle. All overlaps of the remaining patches still have to match.

## A cycle of four directions

**Written example.** This 17-label array differs from [the earlier 17 labels](ratio-example.md). It separates the two linear tests and the two tests for a specified row. Its four projective directions have irrational cross-ratio. It is much smaller than an extremal counterexample.

Use five projected coordinates of sum four, omitting the fifth when counting dimensions. Write $p_j=4e_j$ for the five corners, and $c_i=\mathbf 1-e_i$ for the four centers indexed by $1\le i\le4$. Take one label at each of these nine sites. Around the cycle $12,23,34,41$ put two labels at each site
$$
 v_{ij}=e_k+e_l+2e_5,\qquad
 \{k,l\}=\{1,2,3,4\}\setminus\{i,j\}.
$$
Let $K=\mathbb Q(t)$ with $t=\sqrt2$. Assign zero height to the corners and heights $\pm u_e/2$ to each edge pair. Use
$$
\begin{aligned}
 u_{12}&=(1,1),&u_{23}&=(0,1),&u_{34}&=(1,0),&u_{41}&=(1,-2/t),\\
 \ell_1&=(1,0),&\ell_2&=(0,1),&\ell_3&=(1,1),&\ell_4&=(1,t).
\end{aligned}
$$
On facet $J_i$ given by $x_i=0$, the signs $\sigma_{ie}=\ell_i u_e$ of the two incident pairs are positive one except for $\sigma_{4,41}=-1$. Put $A_i=\sigma_{ie}u_e$ for the incoming edge and $B_i=\sigma_{if}u_f$ for the outgoing edge. They are independent on each facet. Set
$$
                         Y(c_i)=-\tfrac34 A_i+t(A_i-B_i).
$$

**Admissibility.** An integral mean with nonnegative coordinates of sum four has a zero coordinate. The fifth facet has only independent corners. On $J_i$ the row
$$
                 \ell_i Y+(x_1+x_2+x_3+x_4)/4
$$
is binary. Its lower level consists of $p_5,c_i$ and one label at each of the two incident sites. Relative to $p_5$, in the three remaining coordinates the two sites and center have columns $(1,1,0),(0,1,1),(1,1,1)$ up to reordering. Their determinant is one. The upper level has three corners at $x_5=0$ and two edge labels at $x_5=2$. The signed mean of that coordinate is even, forcing any positive comparison entirely into one of these two independent sets. Thus every projected comparison on $J_i$ is detected by $\ell_i$.

**Failure of the joint test on all full-height supports.** Each entire $J_i$ is active because $c_i$ is interior to the simplex of its four corners. Give the other labels small positive weights and adjust the corner weights. Its height span contains both $A_i$ and $B_i$. Any covector $g$ reading $D_{J_i}$ rationally takes rational values on $A_i,B_i$ by the pair differences and on $Y(c_i)$ by the center relation with the corners. Irrationality of $t$ forces $g(A_i)=g(B_i)$. The covectors are exactly $\mathbb Q\ell_i$.

Write $d_e$ for the positive label minus the negative one at the edge $e$. The silent space on $J_i$ contains $\sigma_{ie}d_e-\sigma_{if}d_f$. Modulo the joint span this identifies all four pair differences up to sign. The sign product is negative, so they all vanish there. Every $D_{J_i}$ has only one dimension modulo its silent space and that dimension is generated by a pair difference. Thus the joint span contains every $D_{J_i}$. This argument works for **any** parent cover of the full-height active sets. A larger parent containing $J_i$ still contributes all its silent relations by restriction of readings. Moreover, the four $D_{J_i}$ generate all global relations, since each noncorner label can be expressed in the corners of one such facet. No parent in any such cover has the gain required by the [original linear test](../../../TetraStereo/Combinatorics/ZakharovSixSilent.lean#L116).

**Removing the inconsistent cycle.** Set $V=\ker\ell_1$. Every projected comparison on $J_1$ is protected. Take the other three patches and put $b_i=\ell_iY$ on $J_i$ for $i=2,3,4$. These are rational rows and agree on all retained overlaps. The only shared pairs are $23$ and $34$, both with positive signs on both sides. All shared corners have value zero. Choose all transition factors one. Every exposed comparison lies in a retained patch, where $\ell_i$ is nonzero on $V$. This verifies the hypotheses of [six_switching](WithSwitching.lean#L74). It also passes the new joint linear test. No nonzero detector on an entire retained facet kills $V$, and a common row realizing the three $b_i$ vanishes on the retained silent spaces but is nonzero on an incident pair of each facet.

Complete the common row $r$ by $r(c_1)=0$. The old full-span condition for **this same row** fails. In $J_1$ give $c_1$ mass $1/4$, each of its four incident edge labels mass $1/16$, and $p_2,p_3,p_4,p_5$ masses $(5,4,5,2)/32$. This is a positive mean equal to $(c_1,0)$ on $(X,r)$, with signed representation just the center. The augmented relations still include $d_{12}+d_{41}$ and the relation subtracting the average of the four corners from $c_1$. Their images are
$$
                 (2,1-t),\qquad (-3/4,-2-t/4).
$$
The determinant is $-(13+5t)/4\ne0$. The full span survives, but the surviving comparison is harmless because $\ell_1$ still detects it. An explicit rational completion takes $\ell_1Y$ on $J_1$ for the second row and zero off $J_1$. On each facet one of the two rows recovers its binary test after adding the projected correction.

The four slopes are $0,\infty,1,t$. There is no common projective frame over which all four slopes are rational. Since each pair here occurs on just two facets, this does not force the ordered pair data themselves to be irrational in every realization.

### A smaller test with three directions

Use the five corners and just $c_1,c_2,c_3$. Take pairs at $q_j=2e_j+2e_5$ for $j=1,2,3$ with heights $\pm u_j/2$ where $u_1=(1,0),u_2=(0,1),u_3=(1,1)$. Use $\ell_1=(0,1),\ell_2=(-1,0),\ell_3=(1,-1)$. At $i$ take $A_i,B_i$ to be the other two vectors in increasing index order, signed to have reading one, and use the same center formula as above. This gives fourteen labels.

Any support outside the first three facets would require an integral mean positive in the first three coordinates and lying on the fourth or fifth facet. On the fourth all entries are even, and on the fifth the corners are independent. On the first three facets the lower level of the same binary rule now has independent columns because only the center has $x_4\ne0$ there. Upper parity is unchanged. The signs on the three shared pairs have negative cycle product, giving the same joint obstruction. Protect $J_1$ and use $\ell_2Y,-\ell_3Y$ on $J_2,J_3$. They agree at $q_1$ and on the corners. Set $r(c_1)=0$. Balanced small positive pair weights and adjusted corner weights still give a comparison with mean $(c_1,0)$ on $J_1$. The surviving images $u_2+u_3$ and $Y(c_1)$ are independent by the center formula. This case already lies in the scope of the three-direction bound. It tests the proposed row separately.
