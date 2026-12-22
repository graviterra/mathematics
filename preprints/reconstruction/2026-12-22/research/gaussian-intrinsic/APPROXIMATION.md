# What every realization can do without adding a probe

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $D$ be the complete ranked diagram of the seven readings. An **observable operator** has its graph in $D_2$. An **invisible action** fixes the input cuts setwise. These properties can hold at once.

## 1. An intrinsic scalar algebra

Let $H$ be the total score and $\nu=N(0,3)$ its law in bit units. Every measurable event $E$ of the total defines a projection $P_E$ with distinguished graph. For intervals use both signs of the total and project along the complementary summand. Approximate a general event by finite unions of intervals in probability. The rank of the difference of two such projections is the probability of the symmetric difference, by the joint finite splitting. Their graphs therefore converge. Full first projection, zero vertical kernel, idempotence, multiplication by intersection and splitting of every old relation all pass to the limit. The last property holds at the start because total exterior degree splits each input, and persists under the diagram operations.

For every measurable $f:\mathbb R\to\mathbb Q$, scalar multiplication by $f(H)$ defines a graph in $C(D)$, the [ring of observable scalars](RIGIDIFICATION.md). First take finite sums $\sum q_jP_{E_j}$ on a measurable partition and then approximate countable ranges by finite truncations. The resulting map
$$
               L^0(\nu;\mathbb Q)\longrightarrow C(D)
$$
is a unital algebra embedding, with measurable functions identified almost everywhere. In fact
$$
                  \operatorname{rk}(f(H)-g(H))=\nu(f\ne g).
$$
This finite-splitting identity passes to limits since operator distance is half graph distance and images are rank continuous. An almost everywhere nonzero function has inverse given by its reciprocal.

Consequently,
$$
 \min_{q\in\mathbb Q}\operatorname{rk}(f(H)-qI)
       =1-\max_{q\in\mathbb Q}\nu(f=q)<1 .
$$
A probability distribution on a countable set has a largest atom of strictly positive mass. In particular this algebra contains no field properly extending the rationals. A nonconstant member has noninvertible difference from some rational scalar. This does not classify the entire $C(D)$.

Take $m$ equal-probability total intervals and assign distinct nonzero rational values. The resulting unit $T_m$ fixes all observations and has distance $1-1/m$ from the nearest rational scalar. A quarter is obtained exactly by using two bins of masses $1/4$ and $3/4$. The supremum over observable scalar units is one in every realization. The question of attainment in the center is stronger. Even attainment alone would not show that all nonzero rational polynomials in the operator are invertible.

## 2. Finite observations of the shear can be reproduced internally

Choose the nonzero rational values at different $m$ from pairwise disjoint sets. These same operators work for **all** finite tests, with no dependence on the list of tests. For a test $A$ with $h$ occurrences of the extra graph, let $U$ be the original shear. Then
$$
       \boxed{\qquad \sum_{m\ge1}
           |r(A(T_m))-r(A(U))|\ \le\ h .\qquad}                  \tag{1}
$$
Yet each $T_m$ has a generated graph. In the original realization $\operatorname{rk}(T_m-U)=1$ for every $m$, and the graph distance is two. The operators are also pairwise at rank distance one.

**Proof.** Take a finite list of indices $m$ and the common refinement of their total intervals. On each positive cell the $T_m$ act by distinct rational scalars. Every old relation splits over these cells. The original shear and its conjugator preserve their projections, since both fix every old relation. The [specialization bound](SPECIALIZATION.md) therefore applies on each cell separately with ranks renormalized by its mass. Multiply by that mass, sum over cells and use the triangle inequality. This proves (1) for each finite list, hence for the series.

**A finite guarantee.** For any fixed list of tests $A_i$ using $h_i$ occurrences, the sum of their absolute errors is at most $(\sum_i h_i)/k$ for at least one operator from **any** $k$ distinct members of this sequence. This follows by summing (1) over tests and averaging over the candidates. All candidates sufficiently far out in the sequence are arbitrarily far from rational scalars in the sense that their nearest-scalar distances tend to one.

The quantifiers matter. No single $T_m$ agrees with the shear on all tests. Take the binary intersection of the unknown graph with the specific old graph of $T_m$. Its rank is one at $T_m$ and zero at $U$. Thus each fixed experiment is asymptotically reproduced, while an experiment chosen after seeing the candidate can separate it perfectly.

## 3. General form for commuting operators

The kernel argument proves a more general statement. Allow a family of commuting operators $T_i$ in a ranked extension, each with distinguished graph, each carrying the old predicates into themselves, with every difference $T_i-T_j$ a bijection for distinct indices. For any finite test $A$ with $h$ graph occurrences,
$$
           \sum_i |r(A(T_i))-r_{\rm gen}(A)|\le h,             \tag{2}
$$
where the sum is the supremum over finite subsets. They need not belong to a common field. Here $r_{\rm gen}$ is the [limit under rational specialization](SPECIALIZATION.md).

Use the notation of [the direct proof](SPECIALIZATION.md#7-direct-proof-by-growing-the-kernel-sum). On the product of old relations, each $T_i$ acts diagonally. For $P_i=A_0-T_iJ$ it preserves every other solution space $K_j(V)$ and $K_j(X)$ because the $T_i$ commute and all coefficient matrices are rational. The inverse of any difference also preserves these solution spaces, since its forward action is distinguished, injective and into the specified space, hence onto by strict rank. Therefore $P_iK_j(T)=JK_j(T)$ for $i\ne j$ and either domain $T$, by applying $T_j-T_i$ on the $J$-image.

The same telescoping inequality now holds for the $T_i$, compared with any rational scalar. Conversely, run the argument with distinct rational specializations as the added kernels and compare with any fixed $T_i$. The needed inclusion $P_i S\subseteq JS$ holds because the rational-parameter kernels are invariant under $T_i$. Sending the number of distinct rationals to infinity shows that each kernel dimension at $T_i$ is at least the rational infimum. Thus the same nonnegative deviations and the same mixed bound apply, proving (2).

These are written consequences of the specialization argument. Only the field version of the projected-kernel estimate is covered by the accompanying Lean replay.
