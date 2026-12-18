# An exact failure criterion and two replacement constructions

[Formal ledger](FORMALIZATION.md) · [Combined endpoint](WithFive.lean) · [Case guide](README.md)

The open question is whether a configuration of size $L(6)+1$ can survive **every change of the rational projection**. The formal results below let us look at all configurations of a given size over one field at once. They also show how to change the readings without solving the original bilinear system.

## Why changing the configuration is legitimate

Write $K$ for an exact quotient of the product of the growing prime fields along an ultrafilter, as in [PrimeModel](../../../TetraStereo/Combinatorics/ZakharovSixReverse.lean). The quotient map is onto. An element vanishes precisely when its coordinates vanish on a set in the ultrafilter. A family of points in $K^d$ is admissible if every mixed comparison is separated by some rational-valued affine reading on its positive support. The reading may change with the comparison.

**Reverse transfer.** Any representatives of an admissible array are hollow on a set in the ultrafilter. In particular the assertion extends to arrays with completely different positions or populations in the same field. Here are the ingredients of the proof.

1. For each support the rational-valued affine readings form a rational vector space of dimension at most the label count. [Project the standard basis](../../../TetraStereo/Combinatorics/ZakharovSixFiniteRows.lean) onto that space and clear denominators. The resulting integral rows separate every mixed comparison on that support between them.
2. Lift the finitely many affine coefficients through the quotient map. All their equations hold simultaneously on a set in the ultrafilter. A length-$p$ zero sum forces every lifted integral row on its support to have an integral average.
3. The [record lemma](../../../TetraStereo/Combinatorics/ZakharovSixRecords.lean) bounds the exceptional primes uniformly. If infinitely many primes admitted mixed lists with those integral averages, two distinct primes $p,q$ would give the same support and same bounded tuple of averages. For integers $a,b$ with $ap+bq=1$, use signed coefficient $a$ on each entry of the first list and $b$ on each entry of the second. The signed combination agrees with the first average on all the chosen rows, a contradiction.

The [forward transfer](../../../TetraStereo/Combinatorics/ZakharovSixTransfer.lean) uses the prime-field character obstruction. Thus stabilization in dimension $d$ is equivalent to the absence of an admissible $L(d)+1$ array in **all** fields admitting such a presentation. No specialization assertion for an arbitrary characteristic-zero field is needed.

The [packing argument](../../../TetraStereo/Combinatorics/ZakharovSixPack.lean) puts distinguished rational coordinates and field coordinates into one array. By [restriction and affine recovery](../../../TetraStereo/Combinatorics/ZakharovSixFlats.lean), every section parametrized by $d\le5$ coordinates has at most $L(d)$ labels, using the lower-dimensional theorem in the combined wrapper. Two-level readings remain impossible for any admissible competitor above $L(6)$.

## One new coordinate

Fix a rational projection $X$ and $k>0$ heights $Y$. For a set $S$ put
$$
D_S=\{e\in\mathbb Q^n:\operatorname{supp}e\subseteq S,\ \sum e_i=0,\ \sum e_iX_i=0\},
\qquad Y e=\sum e_iY_i .
$$
On $D_S$ let $E_S$ be the common kernel of the readings $gY$ with $g$ a field covector and $gY(D_S)\subseteq\mathbb Q$. Activity means there is a mixed comparison with exact positive support $S$ whose difference lies in $D_S$.

Choose a proposed rational row $r$ of label values. Keep only the comparisons still active on $(X,r)$. If $Y(D_S\cap\ker r)$ lies in a proper field hyperplane for every surviving support, [exchange](../../../TetraStereo/Combinatorics/ZakharovSixQuotientLine.lean) proves the existence of an admissible array on the new base with just $k-1$ heights. Indeed choose a line outside the finitely many hyperplanes. The quotient by this line has a separate left inverse on each hyperplane. Apply the corresponding inverse before each old test. In particular the row $r$ may be nonlinear in the original points.

The [linear test](../../../TetraStereo/Combinatorics/ZakharovSixSilent.lean) constructs such a row. Take any family of parents covering the active supports with full height span. Form $W=\sum_S E_S$ over those parents. If every parent has $D_S\not\subseteq W$, one rational row can be chosen to vanish on $W$ but act nontrivially on every $D_S$. On each parent a double annihilator argument realizes its restriction as $g_SY$ with $g_S\ne0$. Thus the surviving relations lie in the required local hyperplanes. This construction has no disjointness assumption.

[Common directions](../../../TetraStereo/Combinatorics/ZakharovSixCommon.lean) give an immediate sufficient condition. Discard the parents without full height span. If a single nonzero $f$ kills all $Y(E_S)$, then $fY$ kills $W$ but cannot kill any remaining $D_S$. In particular, a rational face imposes no restriction and different faces may use unrelated nonzero multiples of $f$. This proves the [coincident-direction tetrahedron exclusion](centroid.md) at maximal rational rank three.

## Two heights and cancellations

For $h=4$ partition the active supports arbitrarily. Let $V_i$ be the rational span of the differences of the comparisons assigned to group $i$. Form
$$
 H_i=\{Yd_i:\ d_j\in V_j,\ \sum_j d_j=0\}\subseteq K^2.
$$
Only these height vectors enter the consistency equations. A collection of linear maps on the $V_i$ extends to a single linear map if it sends every such cancellation to zero in total. This is [glue_linear](../../../TetraStereo/Combinatorics/ZakharovSixGlue.lean). Evaluating that map at the label basis vectors gives the two new heights.

[The construction](../../../TetraStereo/Combinatorics/ZakharovSixInteractions.lean) permits three kinds of group at the same time.

* The group is already aligned in the current frame. Its primary readings all have rational directions there. There is no condition on $H_i$.
* At most three primary directions suffice for the group, and $H_i$ is contained in the rational span of a field basis $B_i$ of $K^2$. The basis may vary with $i$.
* At most two directions suffice and the second coordinate is rational on $H_i$.

To see the second case, let $A_i$ be the frame aligning its three directions. Choose a single rational linear specialization $f:K\to\mathbb Q$ fixing $1$, preserving the finitely many primary tests and keeping the matrices $f(B_i)$ and $f(A_i B_i)$ invertible. Matrix entries are specialized individually. The local answer on $d$ is
$$
 f(B_i)\, f(A_i B_i)^{-1}\, f(A_i Yd).
$$
For $Yd=B_i q$ with $q$ rational this is precisely $f(Yd)$. The formula requires no multiplicativity of $f$. The triangular identity gives the same agreement in the third case. Thus every cancellation maps to $f(0)$, and invertibility retains separation within each group.

[The resulting witness](../../../TetraStereo/Combinatorics/ZakharovSixIrrational.lean) is particularly restrictive for groups having one rational-valued reading $p_iY$ on all their assigned supports. If no replacement is possible, for **every** field frame some group has a direction $p_i$ outside the rational slopes of that frame and $H_i$ contains $x,tx$ with $x\ne0$, $p_ix=0$, $t\notin\mathbb Q$. Indeed $p_i$ gives a rational first coordinate on $H_i$. Unless its kernel there has rational dimension at least two, a rational basis for the remaining line and a lift of the first coordinate give the second type of group. The [17-label example](ratio-example.md) has these irrational cancellations but can still change its first row.

## An independent test and the gap

The [finite-field trace](../../../TetraStereo/Combinatorics/ZakharovSixTrace.lean) and [transfer of its moments](../../../TetraStereo/Combinatorics/ZakharovSixMoments.lean) give a different constraint. In dimension $d$, a nonzero annihilating weight for monomials of degrees less than $d$ forces exactly $2^d$ labels over the limit field. Hence a candidate of size at least $97$ in dimension six must have full degree-five interpolation. The [trace note](trace.md) distinguishes this proof from further written consequences.

None of these results proves a suitable row or a suitable grouping exists at the extremal size. For example, a binary promotion can work in the small example but is precluded at the extremal size by the two-level bound. The [critical criterion](../../../TetraStereo/Combinatorics/ZakharovSixCritical.lean) keeps the quantifier over *all* rational rows and *all* admissible competitors. Proving its emptiness, or constructing a witness over a field with an exact prime presentation, would decide dimension six.
