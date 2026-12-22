# Complete vector realizations and the distinction between cuts and their rank closure

**Graviterra · Gaussian flags and reconstruction · Written proofs**

Use the complete finite-arity rank diagram $D$ of [the seven readings](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/SEVEN.md). Write $D^{\rm fin}$ for the input cuts and their **finite** rational constructions before rank completion. Denote by $E_D$ the rational endomorphisms preserving all completed predicates in all arities by inclusion, and by $E_{\rm cut}$ the endomorphisms preserving just the input cuts by inclusion. Preservation of the cuts implies preservation of $D^{\rm fin}$ by linearity.

Here are the conclusions, with the assumptions distinguished.

1. **Even for complete vector spaces** with the smallest-support metric, the existence of an uncountable field in $E_D$ depends on the realization. Both examples have rational dimension continuum, can implement the finite relabeling group, and satisfy the stronger coset condition below. One is the original arithmetic model.
2. The [control construction $Y$](RIGIDIFICATION.md) is incomplete. Taking its vector completion removes the restrictions on infinite strands. The completion admits a uniform $M_2(\mathbb Q)$ action on the closures of all the old predicates.
3. **For bare cuts a different result holds** by [the isomorphism theorem](CUTS.md) and [the total factorization](TOTAL.md). Any two realizations of size continuum satisfying literal intersections and the coset condition are isomorphic on the input cuts. In particular the two complete examples in (1) have conjugate $E_{\rm cut}$ even though their $E_D$ cannot be isomorphic. The [complement theorem](COMPLEMENTS.md) supplies the coset condition for every support-complete realization with literal meets. The conclusion therefore holds throughout that class at this size.

## 1. Two forms of completeness

Require every tuple $x\in V^a$ to have a least distinguished support $\sigma(x)\in D_a$, or equivalently require interpretations of arbitrary meets to be literal intersections. For the equivalence, take the meet of all labels containing a tuple, or use its least support to test membership in a meet. Set
$$
                     d_a(x,y)=r(\sigma(x-y)).
$$
This is a translation-invariant metric since supports of sums are contained in joins and positive rank detects nonzero vectors. The support of a rational matrix image is the image of the support, by testing both images and inverse images. In particular $d_a$ lies between the maximum and the sum of the coordinate metrics $d_1$. Every distinguished subspace is closed for $d_a$. Indeed if $x_j\in P$ tend to $x$, then $\sigma(x)\subseteq P+\sigma(x-x_j)$ forces $r(P+\sigma(x))-r(P)=0$.

Call the following property **coset compactness**. Every countable family of cosets $x_i+P_i$ of distinguished subspaces in a fixed finite arity with the finite intersection property has nonempty intersection. This terminology concerns this particular family of cosets. No compact topology is assumed.

Coset compactness implies $d_a$-completeness. Take a subsequence of a Cauchy sequence, renamed $x_j$, with $d_a(x_j,x_{j+1})<2^{-j}$. Put
$$
       S_j=\bigvee_{i\ge j}\sigma(x_i-x_{i+1}).
$$
Then $r(S_j)\le 2^{1-j}$ by finite subadditivity and length continuity of increasing joins. The cosets $x_j+S_j$ are nested and any common point is the desired limit.

In fact the countable version implies the same assertion for arbitrary families. Let $m$ be the infimum of the ranks of the directions of nonempty finite intersections, and choose nested finite intersections $z_j+L_j$ with $r(L_j)\to m$. Take a common point $z$ for these. For any original coset $x+P$ we have $z-x\in P+L_j$ for every $j$, and
$$
           r(P+L_j)-r(P)=r(L_j)-r(P\cap L_j)\le r(L_j)-m.
$$
Use least support to get $z-x\in P$. The same argument with subspaces shows that any meet can be approximated by a decreasing sequence of finite meets.

For the converse, if every distinguished subspace in every arity has a distinguished complement, then vector completeness implies coset compactness. Write a nested sequence as $x_j+P_j$, put $P=\bigwedge P_j$ and choose a distinguished complement $Q$ of $P$. Project the $x_j$ onto $Q$ along $P$. These representatives stay in their respective cosets and their successive tails differ by elements of $P_j\cap Q$, of rank $r(P_j)-r(P)\to0$. Use completeness and closedness. For the seven readings [all these complements exist](COMPLEMENTS.md).

## 2. The two examples satisfy coset compactness

**Original function model.** Recall the [function quotient](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REALIZATION.md). Membership in a distinguished hat $\widehat P$ is vanishing ultralimit of the normalized log size of the cosets attained modulo $P_n$ by a representing function. If $x$ belongs to a decreasing sequence of hats $\widehat P_j$ with distinguished infimum $\widehat P$, that cost modulo $P$ is at most $r(\widehat P_j)-r(\widehat P)$ for every $j$. This follows by using a representative valued in $P_{j,n}$ and counting its possible cosets. Hence the intersection is literal. The argument works for any rank-closed subdiagram.

For countably many cosets choose representatives for the parameters and for a solution $z^{(k)}$ of each initial list of length $k$. For each $k$ take an ultrafilter-large set of stages $n\ge k$ where all of the first $k$ corresponding coset costs for $z^{(k)}_n$ are below $1/k$. Make these sets decreasing by cumulative intersection. At stage $n$ use $z^{(k)}_n$ for the largest $k$ with $n$ in its set, or zero if there is none. The selected $k$ tends to infinity along the ultrafilter, so every fixed coset condition holds in the quotient. This proves coset compactness.

**The realization bounding division rings.** We use [the construction and proofs in Sections 3–6](COUNTABLE.md#3-the-category-and-the-realizing-vector-space). For clarity, $\mathcal A$ is the small abelian category of distinguished subquotients and graph maps of $D$, and $\mathcal B=\mathcal A^{\rm op}$. Write $W$ for the unary object. The vector space is $\operatorname{Hom}(W,J)$ in $\operatorname{Ind}(\mathcal B)$ for the injective object $J$ of that construction. A tuple in arity $a$ is a map $W^a\to J$. Its membership in the subspace corresponding to $W^a/L$ on the opposite side is vanishing on $L\subseteq W^a$ in $\mathcal B$. The uniqueness-at-limits argument of [Section 6](COUNTABLE.md#6-both-realizations-can-use-the-same-underlying-rational-space) proves literal intersections. Briefly, a nonzero restriction to a supremum in $\mathcal B$ is nonzero on a smaller subobject with image in a finite sum of objects of $\mathcal B$. The positive length of this image cannot fit in the rank defects of a sequence approaching the supremum.

A nested family of cosets now prescribes compatible restrictions to an increasing family $L_j\subseteq W^a$ in $\mathcal B$. They define a map from the filtered union in $\operatorname{Ind}(\mathcal B)$ to $J$. This union maps monomorphically into $W^a$ by exactness of filtered colimits. Injectivity extends the map to $W^a$, as required. No assertion that the filtered union in the large category is the supremum in the small one is necessary. A finite direct sum with relabeled predicates also has literal intersections and coset compactness, coordinate by coordinate.

The original realization has $\mathbb Q_2$ in $E_D$. In the other realization even a family of endomorphisms having pairwise invertible differences in $E_D$ must be countable. Both have dimension continuum, including the optional finite relabeling implementation, by [the counting argument](COUNTABLE.md#5-counting-the-graphs-including-finite-relabelings). Thus imposing vector completeness or even coset compactness leaves a genuine distinction for $E_D$.

## 3. Why the infinite strands disappear

Suppose countably many disjoint central projections onto intervals $I_n$ split all predicates and exhaust the unit in rank, with masses $\alpha_n>0$. Their images and complementary images are distinguished. On each summand use normalized rank and write $d_n$ for its smallest-support metric. The support of a projected tuple is the projection of its support. For one inclusion apply the projection to the support. For the other take the inverse image of the projected support. Both operations are distinguished by the graph of the projection. Thus
$$
                    d(x,y)=\sum_n\alpha_n d_n(x_n,y_n).
$$
Indeed the corresponding finite sums of ranks leave at most the rank of the remaining intervals, times the arity. An arbitrary list of vectors, one on each interval, is therefore realized by the limit of its finite partial sums in any vector-complete realization. Coordinate projections are nonexpanding for the unnormalized metric and determine the limit uniquely. The same argument applies to countably many measurable events splitting the diagram. In particular a complete realization has countable pasting.

In [the control model $Y$](RIGIDIFICATION.md#3-a-realization-constraining-arbitrary-operators) with literal intersections, the finitely supported vectors are dense. Its completion is the weighted product of the completions of the local $V_n=X_n\oplus X_n$. This product is complete by coordinatewise convergence and the uniform bound on tails. In each arity the closures of predicates are products of their local closures, by finite truncation. Each local metric on a doubled model lies between the maximum and the sum of its two separate coordinate metrics, since its supports are the joins of the two supports.

Consequently every fixed rational two-by-two matrix on the doubled coordinates acts on the completion, preserving every predicate closure by inclusion. It acts first on the dense finite-support subspace and is nonexpanding since it preserves each predicate there. Thus the completed space admits $\mathbb Q(i)$ and even a pair of operators with everywhere invertible commutator, for example the two off-diagonal matrix units with commutator $\operatorname{diag}(1,-1)$. The original $Y$ cannot already be complete by its commutator obstruction. This argument makes no assumption that completion of arbitrary local models preserves every existential witness needed for an exact realization.

## 4. Limits of the comparison

The [isomorphism theorem on finite constructions](CUTS.md) applies to both examples. There is a rational linear change of coordinates matching every actual score cut. It cannot match the placements of all rank limits, since then the two $E_D$ would be conjugate. In particular a linear bijection that fixes all cuts in the countable-bound model need not preserve the completed predicates. Transport the uncountable scalar field of the original example along the isomorphism. If every nonzero transported element preserved all completed labels, it would contradict the countability theorem.

The argument uses the coset condition. The following criterion derives it from completeness in the vector metric.

For a nested family $x_n+P_n$ in arity $a$, put $P=\bigwedge_n P_n$. It suffices that $P$ be the kernel of a distinguished map $T:W^a\to W^b$ for some finite $b$. Equivalently $W^a/P$ embeds as a distinguished subobject in a finite power of $W$. Indeed, $r(TP_n)=r(P_n)-r(P)\to0$. Thus $Tx_n$ is Cauchy for the support metric. Its limit belongs to the closed image of $T$, and to each closed coset $Tx_n+TP_n$. Lift the limit to $x$. Then $x-x_n\in P_n+\ker T=P_n$ for every $n$. A distinguished complement to $P$ supplies such a map, but is stronger than this kernel condition.

In particular, the kernel condition holds for the **full arithmetic table**. Use Smith form for the stage submodule $P_n\subseteq M_n^a$ with factors $2^{b_i}R_n$ in a suitable basis. The diagonal map with factors $2^{N_n-b_i}$ in this basis has exactly this kernel, including the two endpoint cases. Its graph belongs to the full table and the graph test gives the desired kernel there. This reasoning does not put the graph into the smaller generated table.

For the Gaussian-generated table the independent [complement argument](COMPLEMENTS.md) supplies the required kernels in every arity. The distinction between the two hypotheses is real in general, even for product diagrams with complementary inputs.

### A product example where vector completeness alone is insufficient

The following example satisfies a product description over a diffuse total and has complemented input predicates. Its failure of coset compactness already occurs in arity one for the finite terms. It is an abstract example, separate from the seven readings.

Let $U_\infty=\mathbb Q^2$, $L=\mathbb Q$ and $W_\infty=U_\infty\oplus L$. Write $a,b:U_\infty\to L$ for the coordinate maps. For distinct rationals $r_j$, $j\ge1$, set
$$
 U_j=\mathbb Q(1,r_j)\subset U_\infty,\qquad W_j=U_j\oplus L\subset W_\infty .
$$
In each $W_i$, including $i=\infty$, take four inputs consisting of its two summands and the graphs of the restrictions of $a,b$. Each graph is complementary to $L$. Use the componentwise interpretation in $Y=\bigoplus_i W_i$, and rank in a fixed arity
$$
                     r(P)=\sum_i w_i\dim_{\mathbb Q}(P_i)
$$
for strictly positive weights with $3w_\infty+2\sum_j w_j=1$. Use the metric closure of finite terms in the product of all coordinate lattices as the fiber diagram. This is a separable complete strict rank diagram. In fixed arity each coordinate is a countable discrete lattice of subspaces in a finite-dimensional rational space. Convergence means eventual equality at every fixed coordinate, by the positive weights and the uniform tail bound. The four operations and rank identities are componentwise. Direct sums implement all operations and all meets literally, using finite supports in the summand index.

The inclusion $W_j\hookrightarrow W_\infty$ carries each input into its namesake, hence every finite term into its namesake by the four operations. This persists on every limit label by eventual equality at the two coordinates. Thus every nonzero label has rank at least $w_\infty$. In particular every nonzero vector has support of rank at least $w_\infty$. The support metric on $Y$ is complete.

Consider the unary finite terms, written by means of the two graph inputs and the summand projections,
$$
                         P_n=\bigcap_{j=1}^n\operatorname{im}(b-r_j a).
$$
The images here use domain $U_i$ and range $L$ on summand $i$. Each $P_n$ is zero on the first $n$ summands and equals $L$ on every remaining summand including infinity. Let $x_n$ put $1\in L$ on the first $n$ summands and zero elsewhere. The cosets $x_n+P_n$ are nested and have no common point in the algebraic direct sum.

For a nonatomic total axis replace $Y$ by $L^0(\nu;Y)$ with pointwise operations and take the same four constant inputs together with upper and lower total intervals. The generated completed diagram is the space of measurable maps into the fiber diagram, modulo almost-everywhere equality and with integrated rank. Indeed finite interval steps with finite-term values are generated by splitting and adding the corresponding interval pieces. These steps are dense by separability, approximation in measure by interval events and the uniform rank bound. Conversely the metric space of these measurable labels is complete by the summable-subsequence argument. The vector interpretation is exact by pointwise witnesses, choosing the first successful tuple in an enumeration of the countable space $Y^m$ for each required arity $m$. Membership is measurable since the vector space is countable and fiber membership for a fixed vector is tested on finitely many discrete coordinates. Decreasing sequences of labels compute literal intersections pointwise, and arbitrary meets reduce to countable subfamilies. Strict inclusion is reflected by testing a countable list of constant vectors restricted to measurable events. The support of a tuple is its pointwise least fiber label, measurable since the tuple takes countably many values.

The smallest-support distance now lies between $w_\infty$ times the mass of disagreement and the mass of disagreement for single vectors. It is complete. But the same constant cosets are incompatible, since a common measurable solution would yield a simultaneous fiber solution off a countable union of null sets. Every finite term here is piecewise constant off finitely many total thresholds. Thus neither the product decomposition, the regularity of the raw terms nor complemented inputs suffice to infer coset compactness from vector completeness.
