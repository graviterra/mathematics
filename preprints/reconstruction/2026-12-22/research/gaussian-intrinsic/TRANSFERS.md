# A fixed list of polynomial matrices for the remaining scalar question

**Graviterra · Gaussian flags · Written proof**

Let $B\subseteq\mathbb Q_2$ be the [constant coefficient field](DEPTH.md) of the seven-reading diagram. We give an equivalent test for membership in $B$ involving only integer polynomial arithmetic on three variables and a fixed finite list of matrix sequences. The test has no Gaussian parameters, highest weights or lift choices. The admissible ways of combining the matrices are specified below. The argument does not establish that $B=\mathbb Q$.

## 1. The matrices

Take the fourteen nonempty subset sums of the following two triples, separately, retaining duplicate values if desired:
$$
                         (1,x,y),\qquad (-y-xz,z,1).             \tag{1}
$$
Let $f$ be any product of these polynomials, with repetitions allowed. A product of no factors is $1$. For a dyadic integer $L$ let $U_L$ be the free module of polynomials in $x,y,z$ with all **individual** exponents in $[0,L)$. Write $t=(x,y,z)$. Define coefficient matrices by
$$
                 f(t)^L u(t)=\sum_{\eta\in\mathbb N^3}
                              t^{L\eta}\,(T_{f,\eta,L}u)(t),
                \qquad u\in U_L .                                 \tag{2}
$$
The sum is finite, and all matrix entries are integers. For each $i$, $\eta_i$ need not exceed the degree of $f$ in variable $i$. In particular for a single factor each index is zero or one. Multiplication of polynomials yields the exact convolution identity
$$
               T_{fg,\eta,L}=\sum_{\beta+\gamma=\eta}
                           T_{f,\beta,L}T_{g,\gamma,L}.
$$
Consequently at most $14\cdot8$ sequences of integer matrices suffice in all the tests below.

**The spatial assignment.** Use any finite box $J$ of nodes in $\mathbb Z^3$, with one copy of $U_L$ per node. Each node subspace is an input. A further input, for any product $f$ and translate $a$ with the relevant nodes in the box, is the column image
$$
 E_{a,f,L}
    =\left\{\sum_\eta \mathbf e_{a+\eta}\otimes T_{f,\eta,L}u:
                                               u\in U_L\right\}.  \tag{3}
$$
Use zero outside the displayed nodes. One may require the whole index box $0\le\eta_i\le\deg_i f$ translated by $a$ to lie in $J$ by enlarging $J$. A test term uses only finite rational sums, intersections, images and preimages on these input subspaces. Matrix operations act on tuple positions, as usual. The individual coefficients in (2) are used together as in (3). We do not assert that arbitrary matrix words in the separate coefficients have generated graphs.

At depth $N$ reduce the matrices modulo $2^N$ and take $L=2^N$. Normalize binary length by $NL^3$, so each node has mass one. Finite terms have ordinary limiting ranks as $N\to\infty$, also with fixed arithmetic scalar graphs. We denote these ranks by $r$. Fixed denominators may be cleared for arithmetic operations.

**Theorem.** For $c\in\mathbb Q_2$,
$$
 \boxed{c\in B\quad\Longleftrightarrow\quad
    \text{some finite test term }P\text{ satisfies }
                   2 r(P\cap G_c)>r(P).}                        \tag{4}
$$
The term $P$ is binary and uses no scalar beyond the rationals. The slope line $G_c$ is on all nodes. Equivalently one may require $P$ to be supported on just one node, retaining auxiliary nodes in the calculation.

## 2. Why the ranks exist

On passing from $L=2^k$ to $2L$ split the new exponent basis into its eight parity classes and divide the remaining even exponents by two. Then
$$
       T_{f,\eta,2L}\equiv I_8\otimes T_{f,\eta,L}\pmod{2^{k+1}}.    \tag{5}
$$
Indeed $f(t)^2=f(t^2)+2H(t)$ for an integer polynomial $H$. In raising this to the power $L$, each term with $j\ge1$ errors has coefficient divisible by $2^{k+1}$ since
$$
             v_2\binom{2^k}{j}+j\ge k-v_2(j)+j\ge k+1 .
$$
The remaining substitution by squares on a parity class gives exactly (5). Replacing a factor in (1) by any polynomial over $\mathbb Z_2$ with the same reduction modulo two likewise leaves its $L$th power unchanged modulo $2^{k+1}$.

For fixed $N$ the normalized ranks are thus **constant** on dyadic $L\ge2^N$. Express any test term as a coordinate projection of a kernel on free variable copies. For an input (3) add its parameter as a free witness and impose the displayed linear equations. For a constant scalar use a primitive pair over $\mathbb Z_2$. For sums and images add witnesses, and for intersections and preimages impose the corresponding equations. Each rank is a difference of two kernel ranks. At fixed $L$ these matrices lift over $\mathbb Z_2$ independently of $N$, so the normalized kernel ranks decrease weakly in $N$ by elementary divisors. After taking the eventual value in $L$ they still decrease. Both limits therefore exist. This argument applies to **all** fixed matrices of noncommuting polynomial expressions in (2) with coefficients in $\mathbb Q_2$, after clearing denominators.

## 3. Realizing every test on a regular shape

Use the incidence ring
$$
    S=R_N[X_1,X_2,X_3,Y_1,Y_2,Y_3]/(X_1Y_1+X_2Y_2+X_3Y_3),
                       \qquad R_N=\mathbb Z/2^N .
$$
Write $V_{p,q}$ for its bidegree $(p,q)$ piece. For any fixed positive integers $a,b$, take $p=aL,q=bL$ and normalize the torus counts by $1/L$. The completed diagram with these degrees and $L=2^N$ is the regular-shape diagram used in [the common coefficient theorem](COEFFICIENTS.md). Indeed by [the dyadic comparison](DEPTH.md#1-dyadic-degrees-and-ordinary-limits) the rank discrepancy from $L'=2^{\lceil\log_2 N^2\rceil}$ vanishes. The proof there applies word for word with fixed positive multiples $a,b$ of $L$ since the same doubling injection adds $2N+2,1$ to the doubled bidegrees, and the strip bound is $O_{a,b}(N/L')$. This also holds for every fixed extra arithmetic slope. Consequently the [scalar criterion](GAP.md) applies to all these shapes. We need no character-projector denominators at the exponentially large degree itself. All claims about distinguished labels at $L=2^N$ below use either explicit rank comparisons or direct polynomial subspaces.

On the chart
$$
                X=(1,x,y),\qquad Y=(-y-xz,z,1)
$$
evaluation is injective on each bidegree. Modulo two this follows by first inverting $X_1,Y_3$ in the incidence domain and then using homogeneity. The reduction has a unit minor, so the injection splits over $R_N$.

**Chart boxes are distinguished.** Use the monomial basis avoiding $X_1Y_1$. For a torus weight $r_i=\deg_{X_i}-\deg_{Y_i}$, write
$$
     h=p-\sum_i(r_i)_+=q-\sum_i(-r_i)_+,\qquad Z_i=X_iY_i .
$$
Factoring off the fixed monomial $\prod X_i^{(r_i)_+}Y_i^{(-r_i)_+}$ leaves the degree-$h$ polynomial basis $Z_2^j Z_3^{h-j}$, since $Z_1=-Z_2-Z_3$. Nonexistent weights have $h<0$. In this basis lower bounds on each of the exponents of $X_2,Y_2,X_3,Y_3$ are the principal divisibility tests by powers of those variables. These are distinguished by [the principal ideal construction](COEFFICIENTS.md#2-propagation-to-larger-gaps) at degree $L'$. They are distinguished also at $L=2^N$. Here is a direct comparison to avoid any large-degree denominator assumption.

Under the doubling injection the image of the principal ideal $X_i^{eL}$ at degree $L$ is contained in the ideal $X_i^{2eL}$ in the auxiliary target, for $i=2,3$, and the same is true for $Y_i$, since these variables are sent to their squares. The monomial injection from the doubled degrees has the same inclusion. For nonintegral $e$ the exponents may be rounded up, with at most one count discrepancy. The target ideal has rank differing by $O_{a,b}(N/L)$ from either image after normalization, by counting normal monomials or by the ratio of the smaller and larger bidegree dimensions. The same bound holds at an endpoint where the residual degree degenerates. Thus each such ideal can be transported along the dyadic comparison. Torus weights are distinguished by centered cuts and the known constant total $p-q$.

Upper bounds on the exponent of either member of the second pair are lower bounds on a member of the third pair with threshold depending continuously on $r/L$, by $j+(h-j)=h$. The reverse direction is identical with the pairs exchanged. Approximate those moving thresholds on a torus grid and pass to the limit. For each fixed exponent the number of monomials in a strip of width $\delta L$ is $O_{a,b}((\delta+1/L)L^3)$, by counting in the normal basis. The zero-$Y_1$ condition is precisely $r_1\ge0$. Consequently any box in the three chart exponents on that half of the normal basis is distinguished. In particular the cube $U_L$ on the chart is distinguished inside bidegree $(2L,L)$.

Translate the finite node box to have nonnegative indices. For sufficiently large fixed $a,b$, every node $s$ is an actual disjoint chart cube
$$
                          t^{Ls}U_L\subset V_{aL,bL}.
$$
Choose $a,b$ so that the $X_1,Y_3$ exponents used to homogenize are nonnegative. The same holds simultaneously for all products and translations in a fixed finite test.

**Each input (3) is distinguished.** Homogenize $f$ as a product of lifted linear forms in the $X$ and $Y$ variables, using (1), and homogenize $t^a$ by the three coordinate forms. Raise this product to the power $L$, and pad by powers of $X_1,Y_3$ as needed to map the initial cube in bidegree $(2L,L)$ to the chosen target. Increase the target degrees beforehand if necessary. The result on the chart is exactly (3).

To justify that this multiplication carries the initial distinguished cube to a distinguished subspace, perform it one linear factor power at a time. At degree $L'$ the multiplication transfer in [the coefficient argument](COEFFICIENTS.md#2-propagation-to-larger-gaps) applies to each single factor separately. For the comparison to degree $L$, the image of the **whole** smaller bidegree under such a power is distinguished by the same divisibility argument as for the coordinate ideals. It suffices to use coordinates adapted to that one factor for the dyadic comparison, making it one of $X_2,Y_2$ there. The other cuts are unaffected by using the adapted comparison. Indeed for a different lift of the same ordered frame the cut error is $O(N/L)$ by the usual expansion, and the formal substitution changes each adapted variable from its square by at most an even numerator divided by $X_1^2$. This gives exactly the same strip error.

Within that principal ideal, the images of the smaller original cuts are obtained by intersecting with shifted cuts, in every frame. Choose each frame lift so that the single primitive factor has only unit nonzero coordinates in it. To do so, lift its binary coordinates as zeros and ones and then correct the lifted basis by a transformation congruent to the identity matching this one vector, or dually this one covector. The lowest weight part of the multiplier is primitive modulo two. Multiplication by that part is injective over $R_N$ by the incidence domain property modulo two and the free normal basis. Thus the least occurring weight of any nonzero section shifts by exactly the least weight of the multiplier. This proves the assertion for input cuts. A split injection preserves all operations with preimages taken relative to its image, and preserves rank convergence since the two fixed shapes have comparable dimensions. Therefore it transports every distinguished relation of the smaller shape. No compatibility among the factors' lifts in different steps is needed. This proves the assertion for (3).

All rational calculations now take place inside the sum of the distinguished node subspaces, with preimages restricted to powers of that sum. A strict inequality in (4) is unchanged by its positive normalizing factor in the larger shape. The intersection with the scalar line computed in that shape is the same intersection since the tested relation is supported on the nodes. The scalar criterion on the shape proves the reverse implication of (4).

## 4. Every generated scalar gives a finite test

Suppose $c\in B$. Take a regular shape with both degrees $K$ and scores normalized by $1/K$. For dyadic $K$ with $K/N\to\infty$ this is always the same diagram, including the constant slope line, by the dyadic comparison. Choose a fixed binary term $P$ with $2r(P\cap G_c)>r(P)$ there. We may take rational centered weights and thresholds. We approximate the entire calculation by (3).

Write $K=dL$ where $d$ is a large **fixed** power of two, $d\ge4$, and $L=2^N$. Evaluate the whole bidegree $(dL,dL)$ on the chart. Its image lies in a finite box of nodes independent of $L$, since all exponents are at most $2dL$ in any one variable. The chart map is a split injection. We compare ranks within this image with its usual unary normalization.

For an input in an adapted frame, take normal monomials $F$ of bidegree $(d-2,d-1)$ in that frame and let $f$ be the corresponding chart polynomial. Choose any lift of the frame. The factors in $f$ reduce to members of (1), and by (5) replacing them by the listed integer forms leaves $f^L$ unchanged modulo $2^N$. The spaces
$$
                                f^L U_L                           \tag{6}
$$
are inputs (3) at translate zero. Each lies in the full bidegree after homogenizing $U_L$ in bidegree $(2L,L)$. For all the indicated monomials in any one frame their sum is direct and split integrally. In fact modulo two the $L$th powers have only exponents divisible by $L$. For each residue triple of exponents, independence follows by Frobenius from independence of the original chart polynomials. This gives a unit minor over $R_N$.

If $w$ is the centered weight list for the given cut and $t$ its threshold, retain the terms (6) for which the weight of $F$, measured with weights $w_i/d,-w_i/d$, is at least $t+3\max_i|w_i|/d$. The entire subspace then belongs to the cut. Indeed the residual homogeneous multiplier has at most $3L$ linear factors in each monomial and can lower the score by at most the indicated margin in any frame.

The relative rank missed is $O_w(1/d)$ uniformly as $L\to\infty$. To see this without any joint-weight assumption, compare the retained number of monomials times $L^3$ to the rank of the original cut in bidegree $(dL,dL)$. In the fixed frame the normal monomials at bidegree $(k,k)$ are the union of two elementary three-dimensional grids:
$$
 \begin{array}{ll}
 \deg_{Y_1}=0:& \deg_{X_2}+\deg_{X_3}\le k,\quad 0\le\deg_{Y_2}\le k,\\
 \deg_{X_1}=0:& \deg_{Y_2}+\deg_{Y_3}\le k,\quad 0\le\deg_{X_2}\le k .
 \end{array}
$$
Their common face has $O(k^2)$ points. The normalized count in each grid cut by the affine weight inequality differs from its volume by $O_w(1/k)$, since boundary cubes lie in strips about a bounded number of planes. Replacing $(d,d)$ by $(d-2,d-1)$ and shifting the threshold by the displayed margin changes volume by $O_w(1/d)$ as well, for a nonzero centered weight. A zero score uses the whole or empty test directly. This proves the error estimate. The whole bidegree itself is approximated to $O(1/d)$ by the sum of all (6) in one frame.

Use the corresponding sums of columns as the input approximants, including an approximant of the whole ambient bidegree whenever needed. For a matrix preimage intersect its domain with the corresponding power of that approximant of the whole space. All calculations are now terms on the node box. Distances in the original image cost at most $O_P(1/d)$ in all by nonexpansion with the fixed finite number of occurrences. The strict inequality survives for sufficiently large $d$. Replacing the normalization by the node normalization multiplies both sides by a common positive factor in the limit. Hence (4) holds.

To reduce the witness to a single node, order the nodes. On the tested relation set both coordinates at the preceding nodes to zero and project to the next node pair, obtaining $P_i$. All these operations use node subspaces. The ranks of the $P_i$ sum to $r(P)$ by successive rank-nullity. The same projections of $P\cap G_c$ land in $P_i\cap G_c$, so the ranks of those latter intersections sum to at least $r(P\cap G_c)$. At least one node has the strict inequality, as asserted.

## 5. A necessary obstruction on a fixed matrix algebra

For a scalar $c$ transcendental over $\mathbb Q$, a witness (4) forces a fixed matrix built from the finitely many sequences (2), rational constants and one scalar variable to have **nongeneric limiting rank** at $c$. Indeed the intersections with the distinct rational slope lines need not be independent for a relation with vertical kernel, but their generic rank is at most $r(P)/2$ by taking any two, since they intersect trivially. Apply the two-kernel formula of Section 2 to $P\cap G_c$. At least one matrix must differ from its rational specialization limit, which exists by [the specialization theorem](SPECIALIZATION.md). The entries can be taken to be noncommuting rational polynomials in the fixed sequences, affine in the scalar. No matrix inverse is needed.

For an irrational algebraic $c$ replace generic rank by rank at its rational companion matrix divided by its degree. Indeed on $P^h$, for the degree-$h$ companion, this normalized intersection rank is again at most $r(P)/2$. Write $M$ for the companion. There is an invertible rational matrix $S$ with $M-SMS^{-1}$ invertible. In fact the polynomial $\det(S)\det(MS-SM)$ is nonzero, as seen in a splitting field by diagonalizing $M$ and taking a cyclic permutation of the distinct eigenvalues. A nonzero polynomial cannot vanish on all rational inputs. The two graphs for $M$ and $SMS^{-1}$ are thus disjoint in the limit, and their intersections with $P^h$ have equal ranks by the change $S$ on the copies. This proves the assertion.

In particular it would suffice for rationality of $B$ to prove these two scalar-extension rank laws for the fixed integer matrix sequences (2). The reduction to the specified **column images** is exact. For unrestricted words in their separate coefficient matrices this last condition is only sufficient.
