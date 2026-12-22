# The measurable space of central projections

**Graviterra** · Gaussian flags and reconstruction · Written proof

Use the [highest-weight reduction](WEIGHTS.md) for the generated seven-reading diagram $D$. Put
$$
 X=\{x\in\mathbb R^3:x_1>x_2>x_3\},\qquad
 d\mu(x)=\frac12\prod_{i<j}(x_i-x_j)^2\prod_i\varphi(x_i)\,dx ,
$$
where $\varphi$ is the standard normal density. These are the coordinates and law of the [highest-weight chamber](RADIUS.md#3-the-distribution-of-the-summands), using $x_i=(2\lambda_i-m)/\sqrt m$ at finite stages. The bounded shift of the integer labels in the distribution proof gives the same limiting law. Write $\Lambda$ for the [ambient scalar ring](ARITHMETIC.md), with distance the image rank of a difference. It is complete since it is the center of the complete ring of ambient graph operators. It is local with residue field $\kappa$. Its units are exactly its elements of rank one.

**Theorem.** The complete generated center has isometric ring inclusions
$$
 L^0(X,\mu;\mathbb Q)\ \subseteq\ C(D)\
                  \subseteq\ L^0(X,\mu;\Lambda).                    \tag{1}
$$
Use almost-everywhere classes and integrated rank distance, and take $L^0$ to mean the completion of finite-valued measurable maps. All three rings have **exactly the same idempotents**, the events of $(X,\mu)$. In particular the center sees both ordered gaps in addition to the total. The embedding on the right uses the concrete arithmetic model. The subspaces representing the three coordinate half-lines are recoverable from the score cuts alone.

Section 4 gives a local criterion for whether a given measurable scalar has a generated graph. The [fixed-shape theorem](COEFFICIENTS.md) shows that the same coefficient ring governs every regular shape. An [alternative proof recovering all three coordinates](SPECTRUM.md) uses a narrow score bin and one tilted flag.

## 1. An invariant hull recovers the extreme coordinates

We give an argument using [the operator proof](WEIGHTS.md), spelling out how to use it for subspaces. Write $A=A(D)$. For a generated unary label $U$ form the distinguished join
$$
                          J(U)=\bigvee_{a\in A}aU .
$$
Finite sums have a sequence with ranks tending to their supremum. Cumulative sums give this join by continuity and strict rank. It contains $U$ and is preserved by every element of $A$. Being generated, it is also preserved by every ambient graph-defined map carrying the inputs into themselves.

**Subspace version of the highest-weight reduction.** Any such $J$ with both preservation properties has representatives
$$
                        \bigoplus_\lambda 2^{t_{N,\lambda}} I_\lambda ,
                  \qquad 0\le t_{N,\lambda}\le N,                    \tag{2}
$$
where now $I_\lambda$ denotes the full isotypic module over $R_N=\mathbb Z/2^N$. The proof uses the same coordinates as [Sections 2–6 of the reduction](WEIGHTS.md#2-coordinates-with-logarithmic-denominators). Here are the changes.

* Replace the length of a commutator by the length
  $$
               e(P,J)=\log_2|(PJ+J)/J|
  $$
  of the induced map from $J$ to the quotient by $J$. This is subadditive in $P$. Replacing $J$ by a nearby submodule changes $e$ by at most twice their unnormalized rank distance. This follows by changing the domain and the quotient submodule separately.
* Decompose representatives by $\lambda$ as for all generated labels. Every fixed pattern grid splits $J$ since all its projections preserve $J$. In taking the diagonal sequence of grids one can use the sum of the intersections with its individual blocks, with vanishing rank loss. The bounded-color argument of Section 4 applies to $e$, using the induced map from the direct sum of input submodules to the direct sum of quotients. Compression to one color has length at most the total length.
* On one block put $J$ in elementary-divisor form $\bigoplus_i 2^{t_i}R_N$ with the $t_i$ increasing. The reversal of this basis has leakage $\sum_i(t_{d+1-i}-t_i)_+$, equal to the distance from $J$ to its nearest uniform ideal $2^t R_N^d$, by choosing a median exponent. Multiplying this reversal by $2^\eta$ loses at most $\eta d$ in leakage. The uniform random compression of the test group in Section 4 has the same distribution after addition of this scaled reversal. Subadditivity therefore bounds the nearest-ideal distance by twice its expected leakage plus $\eta d$. Thus one obtains a uniform ideal on every small pattern box up to vanishing total error.
* For such diagonal ideals a shift from source exponent $t$ to target exponent $t'$ with coefficient of valuation $O(\log m)$ contributes at least $(t'-t)_+-O(\log m)$ to leakage after clearing denominators. Test both directions $E_{12}^{(h)},E_{21}^{(h)}$ to get (3) of the operator proof with distances $|t-t'|/N$. In the large transfer test between two angular intervals of length $l$, the square Cauchy block with a uniform ideal at each end gives at least $l(t'-t)_+-O(l\log m)$ by its determinant bound and elementary divisors. Interchanging $X,Y$ gives the reverse transfer. The interval replacement cost in that argument holds for leakage by changing the source and quotient ideals separately. The same averaging therefore removes $w$.
* After removing $w$ in the alternate ordering, both divided powers $E_{23}^{(h)},E_{32}^{(h)}$ preserve the resulting fiber ideals in the limit, uniformly in $h$. The logarithmic denominators cost $o(1)$, since they can be cleared by a common central unit preserving every submodule. Use the forward and reverse triangular minors of Section 6. The relevant matrix is now a map from diagonal ideals into a direct sum of cyclic quotients, still triangular, so the same successive projection argument applies. The two directions give precisely the absolute differences $|t-t'|/N$ on edges with the smaller endpoint weight. The averaging in (6) of that proof gives (2).

Take $U$ to be the first coordinate upper cut at $a$. All generated maps preserve the ambient decomposition by $\lambda$, and its first count ranges from $\lambda_3$ to $\lambda_1$. Thus $J(U)$ vanishes on $x_1<a$. On $x_1>a$ it must be full up to vanishing rank loss. Here is the quantitative point. Restrict first to a compact subregion with normalized gaps bounded below by $\epsilon>0$ and $x_1\ge a+\epsilon$. The proportion of each such type in $U$ is bounded below uniformly. Indeed choose $u$ within $\epsilon\sqrt m/10$ of $\lambda_1$, $v$ within $\epsilon\sqrt m/10$ of $\lambda_3$, and $w$ within $\epsilon\sqrt m/10$ below $u$. These valid patterns all meet the cut, and there are order $m^{3/2}$ of them per copy, comparable to the entire dimension there. For a uniform ideal in this type the defect of containing $U$ is that proportion times $t_{N,\lambda}/N$ relative to the type. Since $U\subseteq J(U)$, (2) gives zero limiting total defect. The lower bound forces zero total loss from fullness on this region. Exhaust the chamber, using its continuous law. This proves
$$
                          J(U)=\{x_1\ge a\}.
$$
The lower coordinate cut gives $\{x_3\le a\}$ by the reverse choice of $w$ near $v$. Orthogonal annihilation gives the complementary events since the type projections are self-adjoint. The total already gives $x_1+x_2+x_3$, so the middle coordinate is generated too by rectangular approximation. All the resulting event projections are central, by the common splitting over the types.

Approximation in measure now realizes every measurable chamber event. For arbitrary events this means the rank limit of continuity-set approximations, rather than arbitrary pointwise evaluation on a sequence of discrete stage laws.

## 2. Matching nearby shapes

The next step rules out dependence on microscopic variations of $\lambda$. We give estimates on the restrictions of arbitrary finite terms, since they also yield a local generation criterion.

Write $M=\sqrt m$, $p=\lambda_1-\lambda_2$, $q=\lambda_2-\lambda_3$. A single rational copy of type $\lambda$ has a convenient lattice model
$$
       \mathcal V_\lambda=
       \big(\mathbb Z_2[X_1,X_2,X_3,Y_1,Y_2,Y_3]/
                            (\textstyle\sum X_iY_i)\big)_{p,q}
                                    \otimes\det^{\lambda_2},       \tag{3}
$$
with the standard representation on $X$, its dual on $Y$, and the indicated bidegree. See the full flag algebra in [Manon, Section 3](https://arxiv.org/pdf/1206.2535#page=8). To verify the model directly, monomials excluding the factor $X_3Y_3$ form an integral basis by elimination. The dimension is
$$
          D_\lambda=(p+1)(q+1)(p+q+2)/2
$$
by counting monomials. The highest vector $X_1^pY_3^q$ after the twist has weight $\lambda$. The dimension from counting its Gelfand–Tsetlin patterns is exactly $D_\lambda$, proving the rational identification by complete reducibility.

The change to this lattice from the pattern lattice of [Section 2 of the reduction](WEIGHTS.md#2-coordinates-with-logarithmic-denominators) costs only $O(\log(m+1))$ denominator valuation in both directions. For clarity, replace each dual variable with an exterior square and change the twist to $\det^{\lambda_3}$. The model is an integral quotient of tensor products of standard and exterior factors with an integral section on the indicated basis. Thus the two-coordinate isotypic projectors descend with the same logarithmic denominator bound by the character estimate on that tensor product. The rational kernel is invariant and so is preserved by the isotypic projectors. The weight projectors are integral, and the off-diagonal divided powers are integral by the unipotent substitution. There is just one full type. The saturated highest lattice and bounded list of normalized pure moves used in the reduction therefore give the asserted change. In particular all weighted cuts can be computed in (3), as sums of ordinary weight spaces in their lifted frames, at zero limiting cost. More explicitly the adapted weight projectors are intertwined by the rational isomorphism. Clearing the logarithmic denominators of it and its inverse transfers the images in both directions in the rank quotient.

Let $P$ be any finite term on the score cuts with rational operations. Extra scalar graphs are allowed with fixed stage coefficients from $\Lambda$ repeated on all types. Write $P_{N,\lambda}$ for the calculation in (3) modulo $2^N$, using fixed integral representatives of rational operations with denominators cleared. A scalar with a small denominator is represented by the image of its pair of cleared graph coordinates. These local calculations, repeated with their multiplicities, represent the original ambient term.

On a compact part of the open chamber compare two labels $\lambda,\mu$ at distance at most $\delta$ in the normalized coordinates $x$. Choose an auxiliary shape $\tau$ with gaps $\max(p_\lambda,p_\mu),\max(q_\lambda,q_\mu)$ and middle entry $\lambda_2$. All three shapes remain in a slightly larger compact part for sufficiently small $\delta$. If necessary compute this auxiliary type by (3) independently. There are split integral injections from each shape into the auxiliary shape. For $\lambda$ the underlying polynomial map is multiplication by
$$
                        X_1^{p_\tau-p_\lambda}Y_2^{q_\tau-q_\lambda}.
$$
This sends distinct normal monomials to distinct normal monomials, proving the split assertion over all $R_N$. The same formula applies to $\mu$, with any difference of determinant twists recorded in the count vector. The relative codimensions are $O(\delta)$ by the dimension formula. In every adapted frame the multiplier is homogeneous of its indicated degrees. Thus the counts of an input weight move by at most $O(\delta M)$, including the determinant twist. The relation $\sum X_iY_i$ is weight homogeneous and does not alter this estimate.

For a fixed nontotal score, each strip of width $O(\delta)$ has mass $O(\delta+1/M)$ uniformly on this compact region in each shape. Indeed the score is a nonconstant affine function of $(u,v,w)$ with coefficients of order $1/M$. Fixing two coordinates leaves $O(\delta M+1)$ possibilities for the third with nonzero coefficient. There are $O(M^2)$ choices for the others and $D_\lambda$ is bounded below by a constant times $M^3$. Weight dimensions in (3) are the same by its character. For pure total cuts we compare only cells on which all such cut signs stay the same for the two shapes and the auxiliary shape. It suffices to stay away from their finitely many boundary hyperplanes or to choose the auxiliary twist appropriately.

It follows for the injection $i:\mathcal V_\lambda\to\mathcal V_\tau$ that
$$
               \rho_\tau(iP_{N,\lambda},P_{N,\tau})
                        \le C_P(\delta+1/M),                       \tag{4}
$$
where distances are normalized by the target unary length. For an input cut the image of the cut with a boundary strip removed lies in the target cut. The same reasoning applied to its opposite sign gives the other dimension bound using the small codimension. Scalar graph inputs differ by at most the dimension of the missing copies, since the map on the ambient copies splits. Sums, intersections and matrix images commute with the injection. For a matrix preimage the extra solutions in the target project to the missing copies of the domain, and the kernel of that projection is precisely the injected preimage. Thus the additional discrepancy is at most the domain arity times the relative codimension. Nonexpansion of the operations proves (4) inductively. The estimate is uniform in the added scalar values when scalar graphs are counted as primitive inputs.

## 3. A measurable scalar on the chamber

The chamber projections from Section 1 and the ambient scalar sequences give an isometric ring map
$$
         \Phi:L^0(X,\mu;\Lambda)\longrightarrow
                      \{\text{ambient graph operators}\}.
$$
On a simple function first use scalar multiplication on each summand. For continuity sets, the rank of a difference is exactly the integral of its pointwise rank by the stage dimensions and the chamber law. Approximation gives this for measurable events. Rank completeness and continuity of sums and products give the asserted map, with closed image. Its image fixes all old labels by inclusion. For rational-valued functions the graphs are generated. This proves the first inclusion in (1).

Now let $T\in C(D)$ and use [the highest-weight theorem](WEIGHTS.md) to write
$$
                   T=2^{-s_N}\bigoplus_\lambda b_{N,\lambda}I_\lambda .
$$
The clearing factor lies in the image of $\Phi$, so it suffices to place the integral part $B$ in that image. Approximate $G_B$ in rank by a finite term $P$ using old cuts and the extra scalar $2^{s_N}$. This is possible by approximating $G_T$ first, then applying the scaling, which is an ambient isometry. Put
$$
          e_{N,\lambda}=\rho_\lambda(P_{N,\lambda},G_{b_{N,\lambda}}),
            \qquad w_{N,\lambda}
                =\frac{m_\lambda D_\lambda}{d_N}.
$$
The ultralimit of $\sum_\lambda w_{N,\lambda} e_{N,\lambda}$ is precisely the chosen approximation error.

Restrict to a compact chamber region away from walls and from the pure total boundaries of $P$, losing arbitrarily little mass. Partition it into finitely many continuity sets of diameter at most $\delta$, for instance by boxes intersected with compact polyhedral restrictions. For $\lambda,\mu$ in one cell, compare both with the shape $\tau$ from Section 2, taking $\delta$ small enough for its total signs. The image of a scalar graph under a split injection differs from the same graph on $\tau$ by at most the relative codimension. The graph distance of two scalars on $\tau$ is twice their normalized scalar distance. Applying (4) and the triangle inequality therefore gives
$$
  2d_N^{\rm sc}(b_{N,\lambda},b_{N,\mu})
             \le e_{N,\lambda}+e_{N,\mu}+C'_P(\delta+1/M),
  \qquad
  d_N^{\rm sc}(b,c)=1-\frac{\min(N,v_2(b-c))}{N}.                 \tag{5}
$$
Choose one scalar in each occupied cell by minimizing the weighted sum of its distances from the other values there. Averaging that choice with probabilities proportional to $w_{N,\lambda}$ bounds the total error from the chosen constants by $\sum w_{N,\lambda}e_{N,\lambda}+C'_P(\delta+1/M)$ on the retained region. Use zero on empty cells and on the discarded part. Each cell's chosen sequence of constants defines a member of $\Lambda$. The limit operator is therefore in the image of $\Phi$. First choose the original approximation and discarded mass as small as desired, then choose the mesh for this fixed term. This proves $B\in\operatorname{im}\Phi$, hence $T\in\operatorname{im}\Phi$ as claimed.

The ring $\Lambda$ is local, so its only idempotents are zero and one. The inclusions (1) now give the exact classification of central idempotents. In particular the chamber is recovered as a probability algebra, with its named coordinates given by the hull construction and the total. The two gap coordinates carry information independently of the Gaussian total, by the factorization of the chamber density along the diagonal.

## 4. The scalar membership test is local

Fix a countable dense list $\mathcal P$ of finite rational constructions on rational weighted cuts and rational thresholds, including pure total cuts. The density follows from the Gaussian boundary law and continuity of the operations. For a fixed $P$ and $\alpha\in\Lambda$ define
$$
          g_P(x,\alpha)
            =\lim_{\mathcal U}\rho_{\lambda(N,x)}
                           (P_{N,\lambda(N,x)},G_{\alpha_N}),
$$
where $\lambda(N,x)$ is any sequence of shapes whose normalized coordinates tend to $x$. Use the cleared graph prescription of Section 2 and any representative of $\alpha$. Values on the finitely many total boundaries for $P$ may be set to zero. The estimate (4) proves independence of the approximating sequence off those boundaries. Changing a scalar representative costs zero in the limit uniformly in shape, since the same unary copy distance is repeated. In particular $g_P$ is 2-Lipschitz in the operator metric on $\Lambda$ and locally Lipschitz in $x$ off the indicated hyperplanes.

For every $f\in L^0(X,\mu;\Lambda)$,
$$
 \boxed{\quad
   \operatorname{dist}\big(G_{\Phi(f)},D_2\big)
                 =\int_X\inf_{P\in\mathcal P}g_P(x,f(x))\,d\mu(x).
 \quad}                                                          \tag{6}
$$
Indeed for constant $f$ the distance to a fixed $P$ is the integral of $g_P$. To see the exchange with the ultralimit, first truncate to a compact continuity set away from the boundaries. Use a finite grid of small continuity sets, apply (4) to replace each local value by one fixed approximating sequence in its cell, and pass to the limit using the cell weights. The mesh error tends to zero uniformly there, and the omitted mass can be made arbitrarily small. The same reasoning with chamber restrictions and then approximation proves the identity for simple $f$ and finally general $f$ by the Lipschitz bound. This proves the lower bound in (6). For the reverse bound take the pointwise minimum over a finite initial list, using measurable tie breaking. Paste those finitely many old terms on their respective minimizing events using Section 1. The resulting label belongs to $D_2$. Its distance is the integral of that finite minimum. Pass to the limit over the list to obtain (6). In particular the scalar is generated precisely when the integrand vanishes almost everywhere.

## 5. What the residual fields would have to contain

Choose any countable dense rational subalgebra of $C(D)$, writing its elements as sections $f_j$ in (1). This is possible by separability. Off a common null set all its countably many algebra identities hold. Put
$$
                       C_x=\overline{\{f_j(x):j\ge1\}}\subseteq\Lambda .
$$
Then $C(D)$ consists exactly of the sections in the right side of (1) belonging to $C_x$ almost everywhere. In one direction take a pointwise converging subsequence of approximants with summable integrated errors. In the other direction choose for each tolerance the first approximating index at each point and paste on these measurable events. Countable pasting is allowed by truncation and completeness.

Let $\overline C_x$ denote its image in the residue field $\kappa$. Distinct residues have operator distance one, so every residue already occurs among the $f_j(x)$. Almost everywhere $\overline C_x$ is a countable **field**. Indeed for each $j$ replace $f_j$ by one on the event where its rank is less than one. The resulting global graph is generated and has full image rank, hence is a distinguished bijection with generated central inverse. That inverse is pointwise an inverse in $\Lambda$. Applying the section characterization to these countably many inverses gives the assertion for all nonzero residues at once.

Consequently a central operator with no rational eigenvalue exists exactly when $\overline C_x\ne\mathbb Q$ for almost every $x$. An embedding of $\mathbb Q(t)$ exists exactly when $\overline C_x$ has positive transcendence degree over $\mathbb Q$ almost everywhere. Necessity follows by testing the countably many differences or polynomial values for being units. For sufficiency, choose the first $f_j(x)$ with the requisite residue at each point. The choices are measurable by the same countable unit tests. Paste them to get the desired operator.

These are written reductions. They classify the projections and the exact role of the residual fields. They do not decide whether those fields actually enlarge $\mathbb Q$.
