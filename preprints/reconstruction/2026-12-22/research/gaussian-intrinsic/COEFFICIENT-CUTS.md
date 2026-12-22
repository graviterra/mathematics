# The raw cuts retain the entire constant coefficient field

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $D_{\rm fin}$ be the signed weighted cuts of the seven readings and their finite rational constructions. Let $D$ be the rank completion, $D_\cap$ the labels obtained as arbitrary meets of finite constructions, and $B\subseteq\mathbb Q_2$ the [common coefficient field](DEPTH.md). We use the [chamber](CHAMBER.md) $X=\{x_1>x_2>x_3\}$ with its Gaussian law $\mu$.

**Theorem.** Every $c\in B$ has a graph $G_c$ which is simultaneously an increasing rank limit of finite constructions contained in $G_c$ and a decreasing rank limit of finite constructions containing $G_c$. Equivalently, for an ordinary arithmetic scalar $c\in\mathbb Q_2$,
$$
        G_c\in D_\cap \quad\Longleftrightarrow\quad
        G_c\in D \quad\Longleftrightarrow\quad c\in B.             \tag{1}
$$
Hence in **every faithful complete realization** with literal meets the [raw-cut endomorphism theorem](BICOMMUTANT.md) gives
$$
 \boxed{\ Z(E_{\rm cut})=
 \{f\in L^0(X,\mu;B): f\text{ has a version locally constant on a conull open set}\}.\ }  \tag{2}
$$
In particular the two centers $Z(E_{\rm cut})$ and $Z(E_D)$ admit exactly the same abstract fields, even though their idempotents differ. Indeed a field embedding into the latter has countable image by the discrete distance between distinct elements and separability, and its countably many identities hold simultaneously almost everywhere. Evaluation there embeds the field into $B$. Constants give the converse for the former.

The substantive step is to turn **small error** into **zero error** without taking a limit of approximately correct graphs. On a polynomial chart the error space is enlarged a little by allowing every small translation of its monomials. One coefficient of sufficiently low valuation in a box then costs an entire translated box of independent columns. This leaves a large finite union of boxes on which the original error vanishes in rank.

## 1. Local setting and reductions in depth

Work at one regular shape as in [the coefficient theorem](COEFFICIENTS.md#1-the-test-at-a-fixed-shape). Use the ring
$$
 S_N=R_N[X_1,X_2,X_3,Y_1,Y_2,Y_3]/(X_1Y_1+X_2Y_2+X_3Y_3),
 \qquad R_N=\mathbb Z/2^N,
$$
with $V=(S_N)_{p,q}$ of free rank $d=(p+1)(q+1)(p+q+2)/2$. We normalize binary length $\ell$ by $Nd$. The two degrees have fixed positive limiting ratios to $M=\sqrt{2N^4}$. We use the normal monomial basis excluding $X_1Y_1$. Scores are linear forms on the differences of the two triples of exponents divided by the degree scale, in fixed lifted frames. Use centered scores, since the total is fixed.

For a reduction argument we use dyadic $L=L_N=2^{\lceil\log_2 N^2\rceil}$ and $p=\lfloor a L\rfloor,q=\lfloor b L\rfloor$ for fixed positive $a,b$. This represents the same local calculation by taking the ultralimits of the original ratios to $L$ and adjusting score normalization by the fixed limiting scale. Degree changes $o(L)$ cost zero rank by the [nearby-shape comparison](CHAMBER.md#2-matching-nearby-shapes). We divide scores by $L$ here.

We will use the following consequence of [depth comparison](GAP.md#1-no-intermediate-scalar-ideal-is-generated-at-a-fixed-shape). If $F$ is a finite term on these cuts allowing fixed $\mathbb Z_2$ coefficient matrices, and $n=\lfloor N/2\rfloor$, then
$$
 \lim_{\mathcal U}\frac{\ell(\operatorname{red}_n F_{N,L})}{n d}
       = r(F).                                                     \tag{3}
$$
Here the left side is reduction of the **actual submodule**, not recomputation at depth $n$. To recall the proof, express the term as the readout of a kernel on a product of free coordinate domains. This uses separate witnesses for each input, sum, intersection, image and preimage. Use the same integral equations at every depth, clearing fixed denominators. For a kernel $K$ the normalized rank has the same limit at depths $N,n,N-n$ with this $L$. Indeed the eight-copy degree doubling estimate is $O_F(j/L)$ at depth $j$, and summing over dyadic doublings gives the same bound on distance to the infinite degree limit. At fixed degree the normalized kernel length decreases in depth by elementary divisors, hence the infinite degree limits converge as depth grows. Fixed $\mathbb Z_2$ coefficients commute with the doubling maps and have compatible reductions. At fixed $L$,
$$
 \ell(\operatorname{red}_n K_{N,L})=\ell(K_{N,L})-\ell(K_{N-n,L}),
$$
since multiplication by $2^n$ embeds the latter kernel as the kernel of reduction. Thus the reduced kernel misses $o(nd)$ length from $K_{n,L}$, which can only decrease under readout. Applying the kernel limit also with zero readout gives (3).

We need (3) also after intersecting $F$ with certain coordinate boxes. This is justified in Section 2 using rank approximation. In particular **if all elements of the intersection are divisible by $2^n$ in $V$, the intersection has limiting rank zero**. This is where compatibility of depths matters.

## 2. Boxes can be approximated from inside

Evaluate the bihomogeneous polynomials on the chart
$$
        X=(1,t_1,t_2),\qquad Y=(-t_2-t_1t_3,t_3,1).
$$
This is a split injection into a finite coefficient array by the [chart calculation](TRANSFERS.md#3-realizing-every-test-on-a-regular-shape). Modulo two, localization at $X_1,Y_3$ is injective and homogeneity recovers the section from its restriction. A unit minor gives split injectivity at depth $N$.

The part of the normal basis with $Y_1$ exponent zero evaluates to the monomials $t_1^i t_2^j t_3^k$ on the grid
$$
                  i,j,k\ge0,\qquad i+j\le p,\quad k\le q.         \tag{4}
$$
The other part uses the chart with $X,Y$ interchanged, $p,q$ interchanged, and $i+j<q$ there to avoid counting the common face twice. Call these the two charts. Their indicated basis parts give a direct sum of the entire space.

**Claim.** On either part, a finite union of fixed boxes in $(i,j,k)/L$ gives a label which is a rank limit of finite rational constructions contained in that label. Boundaries and bounded rounding shifts cost zero rank.

Here are the details for the first chart. The part itself is selected by torus weight $r_1\ge0$, with $r_i$ denoting the $X_i$ exponent minus the $Y_i$ exponent. A lower bound on an exponent of $X_2,X_3,Y_2,Y_3$ selects a principal ideal, since the normal basis excludes only $X_1Y_1$. By the [multiplication calculation](COEFFICIENTS.md#2-propagation-to-larger-gaps), a lower bound on the $X_l$ exponent selects an upper bound on the largest type count $u$ for the other pair. A lower bound on the $Y_l$ exponent selects a lower bound on the smaller count $v$ for that pair. The limiting shifts of the bounds are fixed at our shape. Both types of tests are upper bounds on the pair radius $u-v$ with thresholds affine in the pair total $u+v$.

More explicitly, for determinant twist $d_0$ and highest weight $(d_0+p,d_0,d_0-q)$, divisibility by $X_l^h$ cuts out $u\le d_0+p-h$, and divisibility by $Y_l^h$ cuts out $v\ge d_0-q+h$. The branching argument applies for the entire admissible range of $h$. Multiplication identifies the smaller bidegree with a saturated subspace, and its interlacing rectangle deletes exactly the specified rows or columns. The logarithmic denominator bound on pair projectors identifies these subspaces in the rank quotient. The small-step restriction used to span by three such images in the multiplication theorem is unnecessary for identifying one image.

The [angular bin construction](WEIGHTS.md#3-the-plane-radius-is-generated) approximates an upper radius bound from inside. In its normalization the finite sum for level $s$ and mesh $\delta$ is zero on radii greater than $s+\delta$ and contains every included bin for radii at most $s$. Use level $s-\delta$ for the desired bound $s$, and cover the bounded angular range. Endpoints follow by the continuous pattern law. Subdivide the pair total into intervals and use the infimum of the desired upper bound on each interval. The error tends to zero by the strip estimates for $u,v$. Pair totals are available as ordinary torus tests. This proves inside approximation of the principal ideal tests.

Now the bounds $i\le I,j\le J,k\le K$ are, respectively, $j\ge p-r_1-I$, $i\ge p-r_1-J$, and $\deg_{Y_3}\ge q-K$. For the moving lower bounds subdivide $r_1/L$ and use the supremum on each bin. The missed strips have relative size tending to zero by counting (4). The second chart uses the same argument with the roles of the two triples exchanged, since the principal ideals for both triples were proved above. Intersections and sums preserve inside approximation by monotonicity and continuity. This proves the claim.

For (3), if a stage box label $W$ is approximated in rank by finite terms, then $F\cap W$ is also approximated by finite terms with fixed coefficients. Reduction never increases unnormalized symmetric distance, since it preserves sums and maps intersections into intersections. Thus normalized distance increases by at most $N/n$. Passing through arbitrarily close approximations proves (3) for $F\cap W$. This also applies to grids with integer side $l=\lfloor\delta L\rfloor$ for fixed $\delta>0$, using bounded rounding changes.

## 3. Counting pivots by polynomial translation

Fix a binary finite term $P$ in rational operations on the cuts. For a scalar $c\in\mathbb Q_2$ choose $A,B_0\in\mathbb Z_2$ with $A\ne0$, $B_0/A=c$, at least one a unit. Set
$$
 E=\{A y-B_0 x:(x,y)\in P\},\quad e=r(E),\qquad
 h=r(P\cap G_c).
$$
Use the same expression for the stage image $E_N$ using integral presentations for the term. The scalar line is the kernel of this readout. In particular $\rho(P,G_c)=e+1-h$.

Fix small $\delta>0$, $l=\lfloor\delta L\rfloor$, and $m=2l$. On the first chart increase the degrees to $p+2m,q+m$. Form $P^+$ by relaxing each nonconstant cut in the given presentation outward by $C\delta$ in normalized scores. Constant predicates stay fixed. Here $C$ is large enough for the finite list of weights. Keep all linear equations and the scalar readout unchanged, obtaining $E_N^+$ in the larger shape. Then
$$
        \lim_{\mathcal U}\frac{\ell(E_N^+)}{N d}=e+O_P(\delta).      \tag{5}
$$
The denominator here still uses the original $d$. This follows from the [nearby-shape estimate](CHAMBER.md#2-matching-nearby-shapes), the score strip bounds and the dimension ratio $1+O(\delta)$. Equivalently embed the smaller shape by a fixed monomial, compare the primitive inputs up to the missing dimension and the strips, then apply continuity to the finite presentation.

For each $0\le s_1,s_2,s_3\le m$ we have a stronger, exact stage inclusion on the chart,
$$
                    t^s E_N\subseteq E_N^+.                       \tag{6}
$$
Indeed multiply all witnesses by
$$
 X_1^{2m-s_1-s_2}X_2^{s_1}X_3^{s_2} Y_2^{s_3}Y_3^{m-s_3}.
$$
It becomes $t^s$ on the chart. In every lifted frame this multiplier has $3m$ factors, changing the normalized scores by at most $C\delta$ in absolute value. The incidence relation is weight homogeneous. Therefore multiplication carries every input into its relaxed version, and respects every equation and the readout. On the other chart use the same construction with $X,Y$ interchanged and with degrees increased by $m,2m$ instead.

Tile the nonnegative exponent octant by integer cubes of side $l$, keeping cubes entirely in (4), or in the corresponding second region. The discarded boundary costs $O(\delta)$ of the total basis. For fixed mesh there are boundedly many cube indices. For a nonzero polynomial $f$ modulo $2^N$ let $s(f)$ be the least valuation of its coefficients. Divide by $2^{s(f)}$ and take the lexicographically least nonzero monomial modulo two as its pivot. The pivot is well defined and translation adds the translation vector to it.

Call a retained cube $C_0$ bad if some chart evaluation $f$ of a vector of $E_N$ has $s(f)<n=\lfloor N/2\rfloor$ and pivot in $C_0$. Here $f$ may use the entire chart polynomial array. Each exponent $z$ in
$$
                     C_0+l(1,1,1)
$$
is reached from that pivot by a translation with all three entries between $1$ and $2l-1$. By (6) this gives an element of $E_N^+$ of valuation $s(f)$ and pivot $z$. Different bad cubes give disjoint translated cubes. Divide each resulting column by its own power of two, lifting the quotients arbitrarily to depth $N$. They are independent modulo two by their distinct first monomials, so a unit minor gives a split injection. Before division each column therefore contributes $N-s(f)\ge N/2$ to the binary length of their span. Chart evaluation preserves that length. We obtain
$$
              \frac{\#\{\text{bad cubes}\}\,l^3}{d}
                         \le \frac{2\ell(E_N^+)}{Nd}.             \tag{7}
$$

In each chart retain the good cubes. Their index sets may be fixed on an ultrafilter-large set of stages since only finitely many choices occur for fixed $\delta$. Let $W_1,W_2$ be the corresponding two coordinate subspaces in $V$. By (5) and (7) they are disjoint and satisfy
$$
             r(W_1)+r(W_2)\ge 1-4e-O_P(\delta).                    \tag{8}
$$
For each $i$, every element of $E_N\cap W_{i,N}$ is divisible by $2^n$ in $V$ on those stages. Otherwise in the chart of that part it is a polynomial supported on good cubes with a pivot of valuation below $n$, a contradiction. Equation (3) now gives
$$
                         E\cap W_i=0\quad (i=1,2).               \tag{9}
$$
We do not assert the same for $E\cap(W_1+W_2)$.

## 4. Exact finite subgraphs at every regular shape

For each chart define $T_i=P\cap W_i^2$. The error of $T_i$ lies in $E\cap W_i$ since $W_i$ is a coordinate subspace over $R_N$, hence (9) implies $T_i\subseteq G_c$. The projection of $P\cap G_c$ to its first component has rank $h$. Its intersection with $W_i$ has rank at least $r(W_i)-(1-h)$, and the corresponding part of the graph lies in $T_i$ since scalar multiplication preserves $W_i$. Thus
$$
 T_1+T_2\subseteq G_c,\qquad
 r(T_1+T_2)\ge 1-4e-2(1-h)-O_P(\delta).                          \tag{10}
$$
The two ranks add since the domains are disjoint. Section 2 allows replacement of each $W_i$ by a finite rational construction contained in it with arbitrarily small loss of rank. This gives a **finite rational subgraph**, retaining the exact inclusion in (10). No coefficient $c$ is used in the resulting term. It is used in selecting the good boxes.

Consequently, at a fixed regular shape, the supremum of the ranks of all finite rational constructions contained in $G_c$ is at least
$$
                       1-4\rho(P,G_c)                             \tag{11}
$$
for every binary finite term $P$. First hold $P$ fixed and let the mesh tend to zero, then take the supremum. For $c\in B$ the [shape theorem](COEFFICIENTS.md) gives such $P$ with arbitrarily small distance. This proves the inside assertion at every regular shape.

## 5. From a shape to the chamber

The local existence statement alone would allow frequencies of error depending on the shape. We need a single global finite construction with **no** error outside its intended region. We use only the open-event approximation in [Section 3 of the raw-cut argument](BICOMMUTANT.md#3-which-central-events-are-intersections-of-finite-constructions), which is independent of the coefficient result here.

Write $a=x_1-x_2$, $b=x_2-x_3$ for the positive gap coordinates, now in the original normalization $2p/M,2q/M$. Fix $0<\epsilon<1$. At each $(a,b)$ take a finite subgraph from Section 4 of rank greater than $1-\epsilon$. Express its inputs using centered weights, with constant tests replaced by zero or full. Centered weights give actual global raw tests, since the equal determinant shift in all coordinates cancels. If a local input originally had a total component, absorb its fixed value at this shape in the threshold. Choose a presentation using separate cut occurrences and rational equations, and tighten every nonconstant cut inward by a small positive amount. By continuity of the cut ranks, the resulting term $T$ still has rank greater than $1-\epsilon$ at $(a,b)$.

For some $\eta>0$ this same global term has local rank greater than $1-\epsilon$ and lies in the scalar graph at every shape in
$$
              a-\eta<a'<a,\qquad b-\eta<b'<b.                    \tag{12}
$$
For the rank use continuity. For the inclusion multiply at the stages from the smaller shape to the original by $X_2^{p-p'}Y_3^{q-q'}$. This is split injective by the normal basis. Its score displacement in every frame is less than the inward margin for small enough $\eta$ and all sufficiently large stages, so it carries all witnesses for $T$ into witnesses for the untightened term at the original shape. It commutes with the scalar error readout. The target error has limiting rank zero, and the dimensions have bounded ratio. This proves the exact inclusion in limiting rank on (12), independently of the total.

The union of the open rectangles (12) has full Lebesgue measure in the positive quadrant. Indeed on every line $b-a=\text{constant}$ each omitted point has a left-hand interval in the union ending at that point. Those intervals for different omitted points on the line are disjoint, so at most countably many points are omitted on each line. Apply Fubini to the measurable complement. The chamber density is absolutely continuous, so the corresponding union of open sets in $X$ has full $\mu$-measure.

Take a countable subcover of this union, then finitely many members $U_j$ covering measure greater than $1-\epsilon$. Write $T_j$ for their terms. Choose finite unary constructions $K_j$ contained in the central summands of $U_j$ so that
$$
                  \sum_j (\mu(U_j)-r(K_j))<\epsilon .
$$
This uses the [inside approximation for open summands](BICOMMUTANT.md#3-which-central-events-are-intersections-of-finite-constructions). The finite term
$$
                      S=\sum_j(T_j\cap K_j^2)
$$
lies in $G_c$. Indeed each summand vanishes off its region and is correct on it, by the local rank calculation with scalar graphs in [the chamber theorem](CHAMBER.md#4-the-scalar-membership-test-is-local). Its rank is at least $(1-\epsilon)^2-2\epsilon$. To see this, first use the full event summands instead of $K_j$. The sum has rank at least $1-\epsilon$ at each covered point, and the replacement costs at most twice the sum of missing unary ranks.

Let $\epsilon$ tend to zero and take cumulative finite sums. They give the increasing approximation to $G_c$ from inside. The [stage annihilator](SPECTRUM.md#5-both-signs-the-middle-coordinate-and-the-centered-part) sends finite terms to finite terms and reverses inclusion isometrically. For $J(x,y)=(-y,x)$, the primitive line prescription gives $G_c^\perp=J G_c$. Hence $J^{-1}S^\perp$ supplies the decreasing approximation from outside. This proves (1). The necessity in (2) and the pasting of constant graphs over a conull open set are [the local constancy argument](BICOMMUTANT.md#4-local-constancy-and-continuity-of-maps). Its sufficient direction now applies to every element of $B$.

**Scope.** The proof identifies precisely how the coefficient question for raw cuts relates to the completed one. It does not decide whether $B$ contains an irrational $2$-adic number. The result uses the mixed-characteristic seven-reading calculation and does not assert the same for general completed rank diagrams.
