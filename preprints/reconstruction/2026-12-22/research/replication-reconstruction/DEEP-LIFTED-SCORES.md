# Realization spaces of paired scores in arbitrary dimension

**Graviterra** · Independent composition

[One-root geometries](DEEP-HIGHER-SCORES.md) · [Two scores](DEEP-TWO-SCORES.md)

Let $\chi$ be a realizable uniform planar order type on $m\ge4$ labels. Use homogeneous columns in $\mathbb R^3$, and write $\mathcal R(\chi)$ for the space of realizations modulo changes of linear coordinates and positive rescaling of each column. Determinant signs are taken up to simultaneous reversal. Concretely this space has a global frame normalization described below. This is the projective convention. [The two-score note](DEEP-TWO-SCORE-TOPOLOGY.md) fixes an affine triangle instead. For a planar order type the latter retains a choice of positive affine chart. With frame columns fixed, normalize the chart functional to take value one on the first column. The available choices form a nonempty convex set given by strict positivity on every other column. A continuous section is obtained by taking local constant choices and combining them by a partition of unity on the normalized realization space. Straight-line interpolation contracts each fiber to the section. Thus the chart does not change homotopy type, though the displayed parametrizations use different spaces.

**Theorem.** For each $d\ge3$ there is a one-root convex geometry $G$ on $1+2(m+d-3)$ labels with closed singletons and
$$
 \boxed{\displaystyle
 \mathcal S_d(G)\simeq\mathcal R(\chi)\times O(d-1).}
$$
Here $\mathcal S_d(G)$ is the space of **all** assignments of finite real $d$-component scores realizing $G$ by maximum observations on additive words, with the subspace topology in the space of score matrices. The primitives and labels are ordered. Every leaf is free. Minimal sets generating the root are a matching of pairs, and one signed choice on every $d$ distinct indices. Fewer than $d$ primitives cannot realize $G$.

For $d=3$ these are the [paired planar examples](DEEP-HIGHER-SCORES.md). For $d>3$ we change the geometry by giving the extra coordinates a lexicographic lifting. Section 5 shows why a direct symmetrization can fail for the earlier independent anchors. The two constructions give the same doubly exponential lower bound after choosing the repeated-squaring order types.

## 1. The uniform construction

Begin with a realizable uniform rank-$d$ configuration of columns $p_1,\ldots,p_M$, $M\ge d+1$. Denote its determinant signs by $\psi$. Let $L$ be a generic column, with all signs of determinants involving $L$ fixed. In Section 4 these choices will be made from $\chi$.

Use a root $z$ and signed leaves $(i,\sigma)$ with $\sigma=\pm1$. The pair of leaves at each index generates $z$. For every $d$-element basis $I$, the unique signed choice generating $z$ has signs
$$
 -\operatorname{sgn}(\alpha_i)_{i\in I},
 \qquad L=\sum_{i\in I}\alpha_i p_i .
 \tag{1}
$$
The closure adds $z$ precisely on supersets of these rules and never adds a leaf. This gives anti-exchange immediately.

In the affine chart $L\cdot w=1$ consider the strict halfspaces $\sigma p_i\cdot w>0$. For distinct indices every choice on fewer than $d$ indices is feasible by independence with $L$. On $d$ indices the evaluations are arbitrary subject to the single relation with coefficients $\alpha_i$ and right side one. Thus exactly the choice (1) fails. Helly's theorem in dimension $d-1$ accounts for every larger infeasible set.

An ordered simplex in this chart suffices to witness every feasible sign choice if its interior contains all the intersection points of $d-1$ distinct hyperplanes $p_i\cdot w=0$. Indeed a feasible strict choice extends to a full strict choice by a small perturbation. The closed polyhedron of the full choice has no lines because the columns span. It has a vertex, necessarily an intersection of $d-1$ hyperplanes. Points of the strict region approach that vertex along a segment. Conversely, if all sign choices on the $d-1$ indices occur in the simplex, choose witnesses in its interior. Their evaluation vectors meet every open orthant. The convex hull contains zero by separation, giving the required intersection in the interior.

Write $T$ for the matrix of simplex vertices. It is invertible and $T^{\mathsf T}L=\mathbf1$. A nonnegative direction $c$ with $\mathbf1\cdot c=1$ yields $w=Tc$. Take zero root score and leaf scores on the rays $-\sigma T^{\mathsf T}p_i$. Then strict root wins have exactly the required signs. Strict wins over finite sets can always be witnessed by rational directions and hence by words. The positive leaf lengths can be chosen to expose all leaves as shown next.

## 2. Removing lengths and symmetrizing the rays

Translate the root to zero, dropping a contractible $\mathbb R^d$ factor. For each leaf $a$ write its score as $-u_a/t_a$ with $\|u_a\|=1$ and $t_a>0$. The root beats it precisely when $u_a\cdot c>0$. Leaf exposure requires, for each $a$, a nonnegative direction $q_a$ with
$$
 q_a\cdot(-u_a)=t_a,\qquad q_a\cdot(-u_b)<t_b\quad(b\ne a).
$$
These equations result from normalizing the winning score to one. For fixed rays the feasible reciprocal lengths $t$ form a convex set, by interpolation of the witnessing $q_a$ along with $t$.

There is a continuous section for any distinct unit rays $v_a=-u_a$ having some positive coordinate each. For every $v$ in the tuple put $b=v_+$ and $\delta=\|b\|^2/2$. Include the $d$ nonnegative vectors $b+\delta e_j$ in a list $W$ indexed by leaves and coordinates. They are independent and have positive dot product with $v$. Take
$$
 P(v)=\left(\sum_{w\in W}(w\cdot v)_+^2\right)^{1/2},
 \qquad t_a=P(v_a).
$$
The direction $\sum_{w\in W}(w\cdot v_a/P(v_a))_+ w$ scores one on $v_a/P(v_a)$ and at most one on every other normalized leaf by Cauchy–Schwarz. Equality would identify the vectors of positive parts and then, by the $d$ independent rows, the two normalized leaves. Thus interpolation of the reciprocal lengths retracts onto this section.

In any realization of the prescribed root comparisons, the two unit vectors at index $i$ can now move by
$$
 u_{i,\sigma}(s)=
 \operatorname{unit}\!\left((1-s)u_{i,\sigma}
       +\frac{s}{2}(u_{i,\sigma}-u_{i,-\sigma})\right),
 \qquad 0\le s\le1,
 \tag{2}
$$
where $\operatorname{unit}(v)=v/\|v\|$. Keep using the continuous length section.

At any root win over a leaf its opposite has nonpositive evaluation, so the win survives. In particular the vectors in (2) never vanish. A matching pair stays infeasible. Where one evaluation was positive the other stays nonpositive, and where both were nonpositive the sum before renormalization stays nonpositive. Each ray has both coordinate signs by the opposite single wins and pair obstruction. No two rays can coincide. For different indices use a simultaneous win over one leaf and the opposite of the other. For the same index use pair infeasibility.

Fix any $d$ distinct indices during the deformation and use the columns $b_i=u_{i,+}(s)$. Every allowed choice of signs on these indices is witnessed by a direction $c$ with
$$
 \operatorname{sgn}(b_i\cdot c)=\sigma_i,\qquad \mathbf1\cdot c>0.
$$
For negative signs, pair infeasibility gives a nonpositive value, which can be made strictly negative by perturbing the strict winning direction in the interior away from the finitely many zero hyperplanes. We have $2^d-1$ patterns. Including their negatives for linear algebra gives all patterns, so the $d$ columns are independent. In particular fewer primitive scores are impossible. On the positive side of $\mathbf1$ at least one pattern must fail, by expanding $\mathbf1$ in this basis and taking signs opposite all nonzero coefficients. A new strict win for the forbidden choice would supply the last pattern. This proves that (2) preserves the entire geometry and retracts onto opposite unit rays.

## 3. Identifying the space of opposite rays

Write the resulting rays as $\sigma b_i$ with $\|b_i\|=1$. In each $d$-subset the coefficients of $\mathbf1$ have signs $\operatorname{sgn}(\alpha_i)$, opposite to the forbidden pattern in (1). Otherwise a different pattern, or more than one pattern if a coefficient vanished, would be excluded. Cramer's rule for the first coefficient gives
$$
 \operatorname{sgn}\frac{\det(\mathbf1,b_{i_2},\ldots,b_{i_d})}
                           {\det(b_{i_1},\ldots,b_{i_d})}
 =
 \operatorname{sgn}\frac{\det(L,p_{i_2},\ldots,p_{i_d})}
                           {\det(p_{i_1},\ldots,p_{i_d})}.
$$
The ratio of the signs of the two basis determinants is therefore constant on bases sharing $d-1$ entries. Connectivity gives a common sign factor for all determinants, including those involving the chart column.

For clarity, normalize a realization of $\psi$ by sending its first $d$ rays to the standard basis, its next ray to the vector of its prescribed component signs, and scaling each remaining column to have first component of absolute value one. The first $d+1$ rays form a projective frame. After the first $d$ are fixed the only remaining freedom is positive diagonal scaling, determined up to a scalar by the next ray. All operations are continuous by uniformity.

The opposite-ray space is homeomorphic to the following data.

* A normalized realization $p$ of $\psi$.
* A choice of $L$ with the prescribed determinant signs and first coordinate of absolute value one.
* An ordered simplex of the kind in Section 1 in the chart $L\cdot w=1$.

Indeed normalize the $b_i$ by the frame map $H$ and choose its overall positive scalar so $H\mathbf1=L$ has the stated normalization. The simplex vertex matrix is $T=H^{-\mathsf T}$. Conversely its rays are $\operatorname{unit}(T^{\mathsf T}p_i)$. The two constructions are continuous inverses.

The chart has continuous affine coordinates given by dropping the first coordinate, since $L_1=\pm1$. Put $r=d-1$. Describe the ordered simplex there by its center $a\in\mathbb R^r$ and the image of a fixed centered ordered simplex under a matrix $\rho U$, where $\rho>0$, $U\in GL_r(\mathbb R)$ and $\|U\|_{\mathrm F}=1$. If the fixed simplex has facet inequalities $\ell_j(x)\le1$, the condition on the intersection points $x_I$ is exactly
$$
 \rho>\max\left(0,\ \max_{I,j}\ell_j\big(U^{-1}(x_I-a)\big)\right).
$$
The right side is continuous, so subtracting it gives a free positive scale. The center is free as well. The normalized matrix space has the homotopy type of $O(r)$ by polar decomposition. This argument splits off the orthogonal factor globally.

## 4. Preserving the original planar realization space

Use $d-3$ successive lexicographic liftings, starting from $\chi$. Preservation of the homotopy type by this construction is classical, see [Adiprasito, Padrol and Theran, Lemma 4.7](https://arxiv.org/pdf/1406.7831). We give coordinates for the precise normalization needed here.

At rank $r$ replace the old columns $p_i$ by $(p_i,t_i)$ and add a new column $a=e_{r+1}$. For the signs take $t_i=\epsilon^i$ with $\epsilon>0$ sufficiently small. Every determinant containing $a$ is an old determinant up to permutation. Every other maximal determinant expands as a linear combination of distinct powers of $\epsilon$ with nonzero old maximal minors as coefficients. Its sign is fixed by the first term. In particular the lifted configuration is uniform, and the sign prescription works over **every** old realization.

Conversely quotienting by the new column recovers the old order type. Normalize the quotient as in Section 3, use the new column as the last basis vector, and use the residual shear to set $t_1=\cdots=t_r=0$. Positive scaling of the last coordinate makes $|t_{r+1}|=1$, possible by uniformity. These conditions fix the remaining freedom. Over a fixed normalized quotient the allowed remaining heights form a nonempty convex set cut out by strict linear inequalities. There is a continuous section. In each determinant expansion, choose $\epsilon<1$ small enough that $\epsilon$ times the sum of absolute values of the later coefficients is less than half the leading coefficient's absolute value. Taking the minimum of finitely many such continuous bounds and halving it suffices. Use these heights, then apply the shear and normalization. Straight interpolation retracts the fibers to this section. Iteration gives $\mathcal R(\psi)\simeq\mathcal R(\chi)$ with $M=m+d-3$.

Finally prescribe $L=p_1+\eta p_2+\cdots+\eta^{d-1}p_d$ with $\eta>0$ sufficiently small. The same leading-term argument gives a continuous choice for all normalized realizations. The full set of allowable $L$ with $|L_1|=1$ is convex since its sign is fixed and all determinant inequalities are linear in $L$. This removes the chart choice by another interpolation. Combined with Sections 2 and 3 it proves the theorem. ∎

**Delay survives lifting.** Take the repeated-squaring configurations of [Lemma 3](DEEP-TWO-SCORES.md#4-sparse-orientation-constraints-that-force-repeated-squaring), with $m=8+4k$. For each required triple include all $d-3$ new indices to obtain a basis of size $d$. Its determinant signs recover the original triple signs by successive contractions. On a connected list of triples use the $2^d-1$ allowed root wins per basis. As in [the integer-column argument](DEEP-HIGHER-SCORES.md#3-from-short-witnesses-to-small-integer-columns), words of length at most $N$ give integer columns of sup norm at most $dN^{d-1}$ realizing those signs up to reversal. One can use the differences of opposite scores to get strict signs on the original words. The same quotient determinant ratio therefore forces
$$
 (d!)^2(dN^{d-1})^{2d}>2^{2^k}.
$$

## 5. A failure of direct symmetrization with independent anchors

The geometry with independent anchors in [the earlier construction](DEEP-HIGHER-SCORES.md) has missing patterns on triples even for $d>3$. The following four-score example shows the issue with (2) for that geometry. Use the tetrahedron with vertices the three permutations of $(16,-9,-9)$ and the apex $(-1/16,-1/16,-1/16)$. An affine function on this tetrahedron is a score difference vector by taking its four vertex values. For three point indices use the root-minus-leaf functions
$$
 f_i^- =x_i,\qquad f_i^+=-x_i-1/4,
$$
and for a fourth, independent anchor use $\pm(1+x_1+x_2+x_3)$. The matching pairs and the three minus leaves are forbidden, since the coordinate sum is always negative. All seven other triples are feasible on the section $\sum x_i=-1$, at permutations of
$$
 (-1/3,-1/3,-1/3),\quad (-1,-1,1),\quad (-3,1,1).
$$
These are interior points of the tetrahedron, since the section has lower coordinate bounds $-118/29$. A small perturbation realizes either anchor sign. Section 2 gives lengths exposing all leaves.

Normalize the two directions at each point index to unit length. At the apex $f_i^-=-1/16$ and $f_i^+=-3/16$, and $\|f_i^+\|<3\|f_i^-\|$ for the four vertex values. Hence every symmetrized minus direction evaluates **positively** at the apex. The forbidden triple has become feasible. This disproves the direct deformation for those independent anchors. The homotopy type of that particular higher-dimensional family remains a separate question.
