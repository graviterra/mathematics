# What the spin and ring proofs change about the seven readings

**Internal working note · 18 December 2026.** Written deductions with an exact finite replay. No Lean verification or literature priority claim for the deductions in this note.

In the [signed approximation criterion](https://github.com/graviterra/mathematics/blob/af8beb815ae5986d55eb694288ff337e45ade589/preprints/gaussian-flags/nested-geometry/CRITERION.md), $D$ is the largest mean squared distance between the totals of two binary bases of the same polarity. Each singleton has mean zero and variance one. Each binary frame and its dual split with opposite scores. Exact matrix independence (A2) is required for complementary blocks, including the entire marked plane against the outside coordinate. Ranks are divided by the rational ambient dimension.

The [four-direction construction](FOUR.md) improves the first example to **1/2**. Three reductions explain the route.

1. For finite signed stages, exact matrix independence forces a tensor decomposition for each separate plane and outside coordinate. The Gaussian limit can be postponed.
2. In the family of rank-one exterior slots defined below, the best possible $D$ is **12/7**. A change of two covector signs attains it. Even nonlinear scoring in the specified class cannot lower it.
3. For unrestricted symmetric finite candidates, the question of approaching zero reduces to a family of finite rational **linear programs**. The geometry is still unknown. The program only optimizes scores once the subspaces have been chosen.

## 1. A separate tensor decomposition for each division

The [spin-return work](https://github.com/graviterra/stereolib/blob/f4f943837ac8c4cbaae58e896f746ec5a648baa6/TetraStereo/Combinatorics/UniversalSpinUnitary.lean#L137) motivates asking for one intertwiner that works on every marking. Its unitary theorem is not being applied to a nonsemisimple algebra.

Fix the six signed plane readings, including all their cuts. Let $E$ be their rational algebra of preserving endomorphisms. Write $N=\dim V$. The outside bins $B_j$ are isolable by intersecting the two opposite cuts. Discard empty bins. By the [stable-chain theorem](https://github.com/graviterra/mathematics/blob/af8beb815ae5986d55eb694288ff337e45ade589/preprints/gaussian-flags/rational-approximation/INDEPENDENCE.md#how-both-blocks-enter), their projections $P_j$ belong to $E$. On every successive simple quotient $S$ of a maximal $E$-stable chain the rank of $P_j$ is $b_j\dim S/N$, where $b_j=\dim B_j$. Indeed subtract consecutive balances and use exactness of applying a projection. The $P_j$ need not commute with all of $E$.

**Elementary proof.** Split every projected bin further as a direct sum of indecomposable marked spaces. A marked direct sum splits every marking. This process terminates by dimension, and every summand projection $e$ belongs to $E$. On some simple quotient $S$ the image $eS$ is nonzero, since an operator acting by zero on all quotients strictly lowers the chain and is nilpotent.

Suppose that two such projections $e,f$ both act nontrivially on $S$. Pick nonzero $u\in eS$ and $v\in fS$. Since $Eu=Ev=S$, there are $a\in eEf$ and $b\in fEe$ with $bu=v$ and $av=u$. The marked endomorphism $ab$ of $eV$ cannot be nilpotent, since its action fixes $u$. For a sufficiently large power its kernel and image split the space and each marking, by applying the same stabilized kernel and image argument on each invariant marking. Indecomposability forces invertibility. Likewise $ba$ is invertible on $fV$. Thus the summands are isomorphic as marked spaces. Conversely, a marked isomorphism and its inverse extend by zero and identify their images on every quotient.

Consequently any simple quotient sees copies of just one marked isomorphism type, all with equal nonzero rank. For each type $t$ choose a quotient seeing it. If it occurs $m_t$ times in total and $m_{tj}$ times in bin $j$, balance gives $Nm_{tj}=b_jm_t$. Write $b_j=g a_j$ with $g=\gcd_j b_j$ and $d=N/g$. Then $d$ divides every $m_t$. Let $W$ contain $m_t/d$ copies of each type. This gives a rational marked identification

$$
V=W\otimes\mathbb Q^d,\qquad A_i=A_i^W\otimes\mathbb Q^d,\qquad B_j=W\otimes\mathbb Q^{a_j},
$$

using successive coordinate blocks on the right. Conversely this form gives exact matrix independence by tensoring the corresponding constructions. This is a separate identification for each of the 28 divisions. It does **not** identify all of those tensor coordinates simultaneously.

**Consequence.** Tensoring finite stages with additive scores preserves exact independence, since the decompositions can be tensored separately for each division. In each product frame the joint law is a product of the corresponding independent sums. Paired total differences add on product bases and are centered. Normalized identical replication therefore preserves every squared comparison distance. Arbitrarily small defects among standardized finite seeds suffice. For each seed choose enough independent copies to achieve any prescribed accuracy in the central limit theorem simultaneously for the finitely many readings. Variances remain one. A diagonal sequence supplies the Gaussian marginals. This removes the extra replication hypothesis from the finite signed A2 search, without producing a small-defect seed.

## 2. Sharp result for rank-one exterior slots

### Family and attainment

In each finite rational vector space $V_j$ take seven nonzero vectors $v_{p,j}$ and seven covectors $\lambda_{u,j}$ with $\lambda_{u,j}(v_{p,j})=0$ exactly for $u(p)=0$ in binary coordinates. Use the tensor product of their full exterior algebras. A positive reading uses one bit per slot, indicating inclusion of its direction in a basis monomial. The upper occupancy space is $v_{p,j}\wedge\Lambda V_j$. The negative bit uses the exterior algebra of the corresponding kernel. In a frame and its dual these are opposite bits. Along a frame the three primal directions together with a basis of the common kernel of the three duals form an adapted basis in every slot.

Allow a **common** coordinatewise nondecreasing function $f$ of the independent positive occupancy bits, centered and of variance one. The negative score uses $-f$ on complemented negative bits. These cuts are intrinsic by monotonicity. This includes nonlinear thresholds and arbitrarily many levels. The plane versus outside test is exact. In every slot decompose into the outside direction and the kernel of its opposite. Every plane point lies in that kernel and every plane covector kills the outside direction. Exterior powers turn this direct sum into tensor factors even for arbitrary regrading of the separate coordinates.

Start with the [four-dimensional slot](https://github.com/graviterra/mathematics/blob/af8beb815ae5986d55eb694288ff337e45ade589/preprints/gaussian-flags/absolute-independence/SIGNED.md#point-and-plane-data). The six edges of a tetrahedron use $e_i-e_j$ on the sum-zero hyperplane in four coordinates. The seventh direction uses an extra coordinate $z$. Keep the three matching covectors $x_i+x_j$. Replace the four triangle covectors by

$$
x_k+\eta_k z,\qquad (\eta_0,\eta_1,\eta_2,\eta_3)=(1,1,-1,-1).
$$

The incidence zero pattern is unchanged. The four triangle covectors now sum to zero and span only three dimensions. For example the covector $x_0+x_1$ restores rank four, since the two corresponding triangle covectors sum to $x_0+x_1+2z$ and the triangle span contains no pure $z$. The assertion in the original example about the four triangle covectors spanning does not apply to this variant.

Take one slot for each of the 168 invertible binary relabellings, using the contragredient action on the dual, and add the fair signs with factor $1/\sqrt{168}$. Each frame total in a slot is the additive exterior score of its three-dimensional span. Two such totals have squared distance twice the union rank minus six, by choosing a basis of the intersection and completing it on both sides. On the dual side use the complementary monomial identification with the exterior algebra of the dual. The costs average over the slots.

| Single-side error | Number of positive frame pairs | Number of balanced dual frame pairs |
|---|---:|---:|
| $6/7$ | 84 | 84 |
| $8/7$ | 42 | 42 |
| $10/7$ | 210 | 210 |
| $12/7$ | 42 | 42 |

The original dual instead gives 42 costs of $2/7$ and 336 of $2$. The worst cost over both signs falls from $2$ to **$12/7$**. By independent repetition the balanced example also has a Gaussian sequence with this same defect. See [exact replay](check_bridge.py) and [results](replay.log).

### Why a nonlinear score cannot beat it

The idea is to charge variance to individual bits as in the [ring-noise Walsh analysis](https://github.com/graviterra/stereolib/blob/f4f943837ac8c4cbaae58e896f746ec5a648baa6/docs/research-notes/geometry/noise/noisy-cuts.md). Expand $f$ in orthonormal Walsh characters and put

$$
w_j=\sum_{S\ni j}\widehat f(S)^2/|S|,\qquad \sum_j w_j=1.
$$

Deleting bits in $J$ by averaging over them loses every nonconstant character meeting $J$, so the variance lost is at least $\sum_{j\in J}w_j$.

Choose disjoint binary frames $B,C$. In one slot put $W=\operatorname{span}(B)\cap\operatorname{span}(C)$ using the lifted directions. Choose subsets of the respective three basis vectors complementing $W$ in the two spans. Call those subsets the deleted vectors. Together they are independent modulo $W$. Each side loses at least one vector if the six directions have rank greater than three. Write $U$ for the span of both deleted sets. Complete $W\oplus U$ in the ambient slot by unused directions.

Filter the exterior algebra by the powers of the ideal generated by $U$. Apply this in all slots, one at a time. Passing to the associated graded cannot increase the distance of two flags. It preserves each marginal rank and the graded space of each intersection embeds in the intersection of the graded spaces. Translate scores to be nonnegative and sum the intersection inequalities over thresholds to see that the pairing can only increase. This gives the distance claim by polarization.

For clarity, the $B$ side admits a basis consisting of its three original vectors, the deleted $C$ vectors and the unused directions. This basis splits the ideal filtration as well. Its retained $B$ vectors project to a basis of $W$ modulo $U$. Interchanging $B,C$ gives the other description. The graded exterior algebra is a direct sum over masks on the common deleted basis in $U$, with the remaining factor the exterior algebra on the quotient. In these coordinates the $B$ total depends only on the deleted $B$ mask $b$ and the remaining factor. The $C$ total depends only on the independent deleted $C$ mask $c$ and that factor.

Write the two conditional flags as $F_b,G_c$. All $F_b$ split in one fixed basis of the remaining factor, and all $G_c$ in another. Thus their respective coordinatewise averages $\bar F,\bar G$ are flag averages within fixed bases. The [metric interpolation inequality](https://github.com/graviterra/mathematics/blob/af8beb815ae5986d55eb694288ff337e45ade589/preprints/gaussian-flags/absolute-independence/REDUCTION.md#L32) applied first to one family and then the other gives

$$
\mathbb E_{b,c} d^2(F_b,G_c)\ \ge\
\mathbb E_b\|F_b\|^2-\|\bar F\|^2+
\mathbb E_c\|G_c\|^2-\|\bar G\|^2+d^2(\bar F,\bar G).
$$

Indeed within each basis the correction term is the ordinary variance of its coordinate weights. Independence of the two deleted masks is essential here. In each frame the three axes use disjoint fair bits, so their conditional variances add. The Walsh calculation charges **at least** $w_j$ on each side whenever the six directions in slot $j$ span more than three dimensions.

Finally a slot can have at most one omission of a point for which the other six span only three dimensions. Two such sets of six share five points, hence a binary basis. Its lift has rank three by duality, forcing all seven into one three-space. There the incidence assumption would realize the Fano plane over the rationals. To see the contradiction, take coordinate directions $x,y,z$ and rescale so that $x+y$ and $x+z$ lift to the corresponding vector sums. The two lines through the seventh point with $z$ and $y$ force its lift to be proportional to $x+y+z$. The line through $x$ then forces the last pair lift to be proportional to $y+z$. The three pair lifts have determinant of magnitude two, contradicting that they lie on a binary line.

Among the 42 unordered disjoint frame pairs each of the seven points is omitted six times. The mean squared cost on these pairs is therefore at least $2(6/7)\sum_jw_j=12/7$. The maximum is at least the mean. This proves the claimed sharp constant for this family only.

## 3. The general search can use one linear program per geometry

This is an equivalence of infimum-zero questions. It does not supply a geometry with small error.

**Symmetry.** Tensor over all 168 binary changes of coordinates and the two polarities, using the dual action on covectors. A polarity swap exchanges the seven positive readings with the seven negative ones using the coordinate pairing, with inverse transpose on the relabellings. Normalize the sum by $\sqrt{336}$. Each complementary division still has its own exact tensor splitting by Section 1. The new comparisons are averages of old mean squares, since the errors are centered and the slots are independent. The tensor permutations give a literal group action. All singleton laws are identical and symmetric, because matched opposite readings have reflected score laws. This does not require the original singletons to be symmetric.

Replace one vector of a binary basis by its sum with another. The [replay](replay.log) gives distance layers $1,6,18,3$ about every one of the 28 unordered frames. All elementary moves of both signs now have equal cost, by symmetry. The unchanged outside coordinate cancels by tensor factorization, as in the [scalar criterion](https://github.com/graviterra/mathematics/blob/af8beb815ae5986d55eb694288ff337e45ade589/preprints/gaussian-flags/nested-geometry/CRITERION.md#L37). Thus for one line, compare $P_p+P_q$ with $P_{p+q}+P_q$, where sums add scores in adapted bases. Write $\epsilon_2$ for the mean squared error of this comparison. The flag triangle inequality gives

$$
\epsilon_2 \le D \le 9\epsilon_2.
$$

**Fix the subspaces and the action.** Assign ordered scores $x_1\le\cdots\le x_K$ to the common levels of masses $\mu_i$. Require $x_{K+1-i}=-x_i$ and $\sum\mu_i|x_i|=1$. The second condition is linear under the first and the order constraints. Ties simply remove cuts. Every remaining cut was available before, so all matrix tests remain exact. Opposite bins get opposite scores. Independent scores in a frame remain independent under these maps.

Choose one basis for each of the two pairs above. Concatenate them as columns $[B\ C]$. Each column has a weight $w_a=x_i+x_j$ read from that pair. We do not need a common basis of all three singleton flags. The paired mean **absolute** error of the two totals is

$$
\epsilon_1=\frac{2\max_{S}\sum_{a\in S} w_a-\sum_{a\in[B\ C]}w_a}{N},
$$

where $S$ ranges over all independent sets of $N$ columns. At a threshold the symmetric rank distance equals twice the rank of all surviving columns minus their count. Integrating gives the formula. Indeed greedy descending selection retains exactly the rank of each prefix of whole weight levels. Shift every weight by the same constant first to avoid negative thresholds. The shift cancels since there are $2N$ columns. The last sum is zero here by symmetry.

Minimize a variable $e$ with $Ne\ge2\sum_{a\in S}w_a$ for every basis $S$. This is a rational linear program. A single greedy rank computation detects a violated constraint, even when individual pair sums reorder. It solves the score optimization with these fixed markings and this normalization.

**Why small absolute error suffices.** Unit mean absolute score alone does not control the tails of its square. For $s\ge1$ use the odd increasing function

$$
f_s(t)=\operatorname{sgn}(t)\min(|t|,\sqrt{s|t|}).
$$

Set $V_s=\mathbb E f_s(X)^2\ge 3/4$, since $f_s(t)^2\ge |t|-1/4$. On nonnegative inputs $f_s$ is increasing and concave, with $f_s(0)=0$. This gives $|f_s(a)-f_s(b)|^2\le2s|a-b|$ by subadditivity for like signs and the sum-of-squares inequality for opposite signs. Checking like and unlike signs also gives

$$
|f_s(a)+f_s(b)-f_s(a+b)|\le\min(|f_s(a)|,|f_s(b)|).
$$

The left side vanishes if both inputs have magnitude at most $s/2$. For independent inputs $X,Y$ in either pair its mean square is at most $2\Pr(|X|>s/2)V_s\le4V_s/s$. Compare the transformed pair sums through the two flags obtained by transforming the old totals directly. The first and last comparisons use the corresponding pair bases. The middle comparison uses a common basis for the two old totals. After normalizing each transformed singleton by $\sqrt{V_s}$ the triangle inequality gives

$$
\sqrt{\epsilon_{2,\mathrm{new}}}\le 4/\sqrt s + \sqrt{8s\epsilon_1/3}.
$$

Taking $s=\epsilon_1^{-1/2}$ for small positive errors forces the right side to zero. For zero error send $s$ to infinity. Strict monotonicity preserves every distinct cut. Replication then gives Gaussian marginal limits. Conversely a successful sequence can be symmetrized and Gaussianized as above. Its means of absolute scores stay bounded away from zero by convergence to the normal law and bounded second moments, and $\epsilon_1\le\sqrt{\epsilon_2}$ before rescaling. Thus approaching zero in this family of linear programs is necessary and sufficient.

**A concrete obstruction to test.** For an upper tail of $t\le\lfloor K/2\rfloor$ levels, give it score $+1$, its mirror $-1$, and the middle zero. Let $m_t$ be the mass of both tails together. For each selected basis $S$ let $h_t(S)$ count upper endpoint occurrences minus lower occurrences, counting both labels of each chosen column. Every allowed score vector is a nonnegative combination of these steps with coefficients $a_t$ and $\sum_t a_t m_t=1$. Finite minimax gives the LP optimum

$$
\frac2N\max_{\nu}\min_t\frac{\mathbb E_{S\sim\nu}h_t(S)}{m_t},
$$

where $\nu$ ranges over distributions on bases. In particular, a uniform positive lower bound for the problem would follow from one distribution per admissible geometry that biases **all** tails by a fixed fraction of $Nm_t$. A construction must defeat every such simultaneous bias. Finding or excluding those geometries remains the unresolved step.

### Exact check on the four-direction geometry

The [score replay](line_fit.py) applies the column-basis program to one elementary move of [the four-direction construction](FOUR.md). Each line consists of three pairwise disjoint four-dimensional supports, with nine-dimensional joint span. Thus the map from their external direct sum to the span has a three-dimensional kernel projecting injectively to each factor. Choose bases along those projections. The configuration becomes three independent two-dimensional blocks $(p,q,r=p+q)$ plus three private directions, one per point. The unused dimensions have identical multiplicities on both sides and cancel.

In each two-dimensional block the degree-one basis change is a shear. The other two exterior degrees are one-dimensional. Split by all three degrees and the three private occupancies. The resulting 216 pieces have dimension at most eight. For common scores $(-a,-b,0,b,a)$, the normalization is $a+4b=8$ and $0\le b\le8/5$. Between crossings of two pair-sum weights the optimal greedy basis stays optimal, so the objective is affine. Checking every breakpoint against a separate direct threshold-rank sum gives the following values.

| $b$ | $a$ | Absolute cost |
|---:|---:|---:|
| 0 | 8 | 13/8 |
| 8/7 | 24/7 | 45/56 |
| 4/3 | 8/3 | **2/3** |
| 8/5 | 8/5 | 29/40 |

This checks the LP on the fixed five-level ordering. The $2/3$ here is a mean **absolute** cost under mean absolute normalization. The $1/2$ in the main note is a mean **squared** cost under variance normalization.
