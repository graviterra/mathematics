# A quantitative obstruction to representing a scalar graph by cuts

**Graviterra · Gaussian flags · Written proof**

Any finite collection of signed singleton cuts has a common positive-rank summand where every input reports just full or zero. Its size can be bounded independently of the complexity of the linear operations performed after the observations. The resulting lower bound applies even when approximating a graph in the **completed** diagram.

For the [seven Gaussian readings](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/SEVEN.md), let $F$ be a total graph in the completed generated diagram satisfying
$$
               F\cap\operatorname{graph}(qI)=0
                      \quad\text{for every }q\in\mathbb Q.
$$
This is necessary for any distinguished scalar generating $\mathbb Q(t)$. If $G$ is **any** finite binary relation obtained by sums, intersections and rational matrix images and preimages from signed singleton cuts at $k$ distinct thresholds after converting signs to upper or lower bounds on the inclusion score, and optionally arbitrary total cuts, then
$$
 \boxed{\quad
 \rho(F,G)\ge
 \Pr\left(R<\frac{\min_{1\le j\le k}|H-3u_j|}{\sqrt6}\right)
 \ge \frac{c}{(k+1)^8}.\quad}                                   \tag{1}
$$
Here $H\sim N(0,3)$ and $R\sim\chi_8$ are independent, the $u_j$ are the converted thresholds, the empty minimum is infinity and $c>0$ is absolute. The quantity $G$ need not be a graph. The estimate does not charge the number of times a threshold is used, the number of frames or the size of intermediate matrix tests.

## 1. Joint bound for arbitrary weights

The argument works for every fixed number $d\ge2$ of binary coordinates in the exterior tensor construction, with $m\to\infty$, ring depth $N\to\infty$, $\log m=o(N)$ and $N=o(\sqrt m)$. In particular $d=3$, $m=2N^4$ is covered. For a frame write $A$ for its standardized inclusion scores and $H=\sum_i A_i$ for their common total. For a weighted input $w\cdot A\ge u$ put
$$
   \beta=\frac1d\sum_i w_i,\qquad v=w-\beta\mathbf1.
$$
For the finite list of inputs of $G$ define
$$
   b(h)=\min_{v_j\ne0}\frac{|u_j-\beta_j h|}{\|v_j\|_2}.
$$
Total and constant tests impose no restriction in this minimum. We prove
$$
              \rho(F,G)\ge\Pr(R<b(H)),\qquad
              H\sim N(0,d),\quad R\sim\chi_{d^2-1}
              \quad\text{independently}.                       \tag{2}
$$
The chi distribution denotes the norm of a vector of independent standard normals. Formula (1) follows by substituting $w=e_i$. Any finite list with no nonconstant input satisfying $\sum_i w_i=u=0$ has $b(H)>0$ almost surely. Thus a graph built by finite operations from such inputs always has a rational eigenvalue on a positive-rank subspace.

## 2. Rational projections that survive the mixed-characteristic limit

Write $V=\mathbb Q^d$ for a single defining space. Over the rationals the module
$$
                       (\bigwedge^*V)^{\otimes m}
$$
splits into isotypic components for polynomial representations of $\mathrm{GL}_d$ with highest weights $\lambda_1\ge\cdots\ge\lambda_d\ge0$. We use [Schur–Weyl duality](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec01.pdf#page=4) and the [character formulas](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec03.pdf). We need the following denominator estimate to make use of this splitting over the finite rings.

Fix the exterior degree of each slot, of sum $j\le dm$. The corresponding summand is an integral quotient of the tensor power $V^{\otimes j}$ by alternating within the designated groups of positions. It has an integral section as a map of abelian groups, obtained by choosing ordered tensor representatives of the wedge monomials. On $V^{\otimes j}$ the central character projector is
$$
      P_\lambda=\frac{f^\lambda}{j!}\sum_{\pi\in S_j}
                      \chi^\lambda(\pi^{-1})\,\pi,
      \qquad f^\lambda=\chi^\lambda(1).
$$
It preserves the rational kernel of the quotient since that kernel is a $\mathrm{GL}_d$-submodule and this is an isotypic projector. It therefore descends by composing with the integral section and quotient. Equivalently it commutes with the alternating conditions, as a central element of the symmetric group algebra.

Each entry on tensor words has $2$-adic valuation at least $-d^2\lceil\log_2(j+1)\rceil$. Indeed [Frobenius' character formula](https://www.ma.rhul.ac.uk/~uvah099/Maths/SymComb.pdf#page=19) expanded in the Vandermonde gives a signed sum of counts of $d$-colorings of the positions, of specified multiplicities, fixed by $\pi$. A coloring is constant on each cycle, giving the power-sum factors. For fixed input and output words and a fixed coloring, the number of permutations carrying the input to the output and fixing that coloring is zero or $\prod_{a,b}n_{ab}!$, where $n_{ab}$ counts positions with input letter $a$ and color $b$. The product has valuation at least $j-d^2\lceil\log_2(j+1)\rceil$ by the binary digit-sum formula for factorial valuations. Division by $j!$ gives the claim. It holds after descending to the exterior quotient and after summing **any** selection of isotypic projections.

Thus every such selection defines an idempotent in the [function realization](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REALIZATION.md) with a graph in the full ambient lattice. Indeed, clear a common $2$-power denominator $2^s$ with $s=O_d(\log(m+1))=o(N)$. Reduce the integral-at-two matrix $B=2^sP$ modulo $2^N$, and divide by $2^s$ on the quotient. Multiplication by this sequence of scalars is invertible on the quotient and every distinguished subspace. In arity $a$ its kernel and cokernel log sizes on a stage submodule are at most $as$ times the ambient unary module rank, so pointwise lifting after subtracting representatives costs zero in the limit. The relation $B^2=2^sB$ proves idempotence.

The limiting rank of the projection is the limiting rational rank fraction. At a stage, the rational image intersected with the $2$-adic lattice is a saturated direct summand of rank $r$, the ordinary rank of $P$. The image of $B$ lies inside that lattice summand and contains its $2^s$ multiple. After reduction its log size lies between $(N-s)r$ and $Nr$. No semisimplicity of the finite rings is assumed.

Every chosen projection commutes with all the simultaneous basis changes, and with the count-space projections in any lifted basis by torus equivariance. Consequently it splits every input cut, independently of the frame. Use the identical projections on all relabeled copies. This splitting persists for finite operations in every arity and for rank limits by continuity. In particular both $F$ and $G$ split over these projections, whether or not the projections are themselves in the smaller generated diagram.

## 3. The distribution of the summands

The finite law in this section is the classical Krawtchouk ensemble for exterior powers in [skew Howe duality](https://doi.org/10.1112/jlms.12813). We derive the fixed-dimension normalization because it controls the quantitative rank bound.

Use dimension fraction to weight $\lambda$ and put
$$
    \delta_i=d-i,\quad l_i=\lambda_i+\delta_i,\quad s=m+d-1,
    \quad x_i=\frac{2l_i-s}{\sqrt m},\quad
    \Delta(l)=\prod_{i<j}(l_i-l_j).
$$
The letter $s$ here is unrelated to the denominator above. We have $s\ge l_1>\cdots>l_d\ge0$. The character of the full representation is $\prod_i(1+z_i)^m$. Multiply by the alternant $\det[z_i^{d-j}]$ and read the coefficient of $z^l$ using the Weyl character formula. This gives the multiplicity
$$
  \det\left[\binom m{l_i-d+j}\right]_{i,j=1}^d
       =\Delta(l)\frac{\prod_{a=0}^{d-1}(m+a)!}
                           {\prod_i l_i!(s-l_i)!}.             \tag{3}
$$
To see the determinant evaluation, multiply row $i$ by $l_i!(s-l_i)!/m!$. Its entries become falling factorial products $(l_i)_{d-j}(s-l_i)_{j-1}$ of degree at most $d-1$ in $l_i$. The determinant is a constant times the Vandermonde by expanding in the monomial basis. Evaluate at $l_i=d-i$, where the original determinant is triangular with diagonal one.

The dimension of the irreducible factor is $\Delta(l)/\Delta(\delta)$. Multiply (3) by this factor and divide by $2^{dm}$. The resulting probability of $l$ is
$$
  \frac{\Delta(x)^2}{\Delta(\delta)}
  \left(m^{d(d-1)/2}\frac{\prod_{a=0}^{d-1}(m+a)!}{(s!)^d}\right)
                      \prod_i 2^{-s}\binom s{l_i}.              \tag{4}
$$
The parenthesized factor tends to one. Thus $x$ converges in law to a random vector on the ordered chamber $x_1>\cdots>x_d$ with density
$$
                   \frac{\Delta(x)^2}{\Delta(\delta)}
                               \prod_i \varphi(x_i),              \tag{5}
$$
where $\varphi$ is the standard Gaussian density. Indeed (4) is a fixed polynomial tilt of independent centered binomial variables restricted to the chamber. The ordinary central limit theorem applies, the chamber walls have zero limiting measure, and every fixed moment is uniformly bounded by the subgaussian bound for normalized sign sums. This justifies the polynomial tilt by truncation and also gives normalization.

Let $H=\sum_i x_i$, $R=\|x-(H/d)\mathbf 1\|_2$. At the stage $H$ is exactly the standardized total degree $(2|\lambda|-dm)/\sqrt m$. The density (5) separates the total coordinate from its orthogonal complement because the Vandermonde and the order constraints are translation invariant along the diagonal. In the $(d-1)$-dimensional complement the squared Vandermonde has degree $d(d-1)$. The radial density is therefore proportional to
$$
              r^{d-2+d(d-1)}e^{-r^2/2}=r^{d^2-2}e^{-r^2/2}.
$$
This proves the independent Gaussian and chi laws in (2).

## 4. Reading a finite term on the common summand

In any lifted frame the counts $c_i$ of a surviving monomial type are a weight of the irreducible representation labeled by $\lambda$. Their decreasing rearrangement is majorized by $\lambda$, by [Young's rule](https://www.ma.rhul.ac.uk/~uvah099/Maths/SymComb.pdf#page=18) on the covering tensor power. The counts sum to $|\lambda|$. Since $A_i=(2c_i-m)/\sqrt m$ and the shift $(d+1-2i)/\sqrt m$ from $(2\lambda_i-m)/\sqrt m$ to $x_i$ increases the upper partial sums while preserving the total,
$$
            \|A-(H/d)\mathbf1\|_2\le R.
$$
This follows by convexity of the square under majorization. Hence on the entire summand, in each frame separately,
$$
                 |w\cdot A-\beta H|\le\|v\|_2 R.
$$
No joint classical realization of all frame scores is needed.

Select the summands with $R<b(H)$, separating them further by the finitely many sign patterns of the diagonal tests $\beta_j H\ge u_j$. Use the same selection in each relabeled copy. The limiting rank of their sum is $\Pr(R<b(H))$, since the boundaries are null for the limiting laws. Constant tests have a fixed sign. If a nonconstant test has $\beta_j=u_j=0$, the stated bound is zero and needs no argument.

On each selected part $B$ every input is either the whole part or zero. Consequently $G$ restricts to $B\otimes_{\mathbb Q}L$ for some $L\le\mathbb Q^2$. The restriction of $F$ is a total graph on $B$ by splitting, hence has rank $r(B)$. If $L$ is zero or full the distance of these two restrictions is $r(B)$. If $L$ is a line, it is either vertical or a rational scalar graph. Thus it meets the restriction of $F$ only at zero and their distance is $2r(B)$. Summing proves (2).

For (1) the density of $H$ is everywhere less than $1/4$. With probability at least $1/2$, its distance from all $3u_j$ is at least $1/(k+1)$ by the union bound. The chi density for $d=3$ is $r^7e^{-r^2/2}/48$. Integrating up to $1/(\sqrt6(k+1))$ gives (1) with
$$
                     c=\frac{e^{-1/12}}{768\cdot6^4}.
$$

**If implementing graphs are included.** In the seven-reading model, allow the graphs of the finite group of order $g=168$ acting by left permutation on the relabeled copies, both in the completed diagram for $F$ and among the primitive inputs for $G$. The same estimate (2) holds with its right side divided by $g$. Indeed every selected part $B$ splits as $g$ identical summands of rank $r(B)/g$. The term there is a tensor product of a single summand with a rational relation on the regular representation, since its cut inputs are full or zero uniformly on the copies. The first-projection defect and vertical kernel of this relation have ranks that are integer multiples of $r(B)/g$. Either defect gives at least that much distance from a total graph if nonzero. If the relation is a graph, its map commutes with the right regular action, since each coefficient predicate does. Therefore the line of constant vectors is invariant, with a rational eigenvalue. The corresponding piece of the graph has rank $r(B)/g$ and misses $F$, so the distance bound again holds. Rank counting on the copies is valid in the ambient model because rational coefficient changes act on their tuple indices.

## 5. A test for incomplete families, even with rank limits

The same bound (2) holds for every $G$ in the rank closure of the terms on **any set of permitted inputs**, using the infimum over those inputs in $b$. The function $b$ is measurable since an infimum of continuous functions is upper semicontinuous, and the empty or infinite value needs no approximation. Each finite term obeys the bound because its minimum is at least this infimum. Distance to $F$ is continuous, proving the claim.

In particular if $b(h)>0$ on a positive measure set of totals, the completed diagram generated by that family has **no** total graph avoiding rational eigenvalues. This follows by taking $G=F$ in (2), since the right side is positive by independence. For singleton tests alone, the permitted converted thresholds must therefore be dense on the entire real line for such a graph to exist. For a scalar graph preserving every signed weighted cut of the full diagram, the same density is necessary even after omitting any subcollection simultaneously split by one common binary frame.

Suppose certain additional cuts all admit one common adapted frame, with the orders allowed to vary. Omit these cuts when forming $b$. For each approximating term, first form the selected summands of Section 4 using the other tests. Within each such part, split further into finitely many cells recording the additional cut memberships in their common frame. This is possible since the count projectors for this frame commute with the selected summand projections. A general target graph need not split over these smaller cells.

Here is the requisite argument. On a selected part $B$, the approximant is a sum of $B_i\otimes L_i$ over the cells $B_i$, with rational $L_i\le\mathbb Q^2$. If $F$ is a **scalar graph** preserving the signed weighted cuts of the full diagram, then it does commute with each cell projection. These projections use intersections of complementary signed cuts in the common frame, and the graph also splits over $B$ by Section 2. Thus $F$ restricts to a graph on every $B_i$, and the argument in Section 4 applies cellwise. This extra omission rule is asserted only under that preservation assumption. It holds for a candidate central scalar from the complete Gaussian-generated diagram. In particular all homogeneous cuts from one common frame can be omitted for that purpose.

**Consequence for arbitrary scalar actions.** Suppose both signs of the total are retained at every threshold and $b(h)>0$ on a set $S$ of positive Gaussian measure, using all permitted nontotal inputs. The same obstruction applies to each restriction to a total interval meeting $S$ in positive measure. Indeed intersect the selected projections also with that interval and normalize ranks there. Partition the total axis into countably many intervals each meeting $S$ in positive measure, using quantiles of the law restricted to $S$. In the [realization forcing local scalar graphs](RIGIDIFICATION.md), Section 3, every operator preserving the given inputs has a distinguished scalar graph on at least one such interval. There it agrees with some rational scalar on a nonzero subspace, since otherwise (2) would exclude its graph. Hence every element of every invisible division ring in this realization is rational. A nonzero difference from a rational scalar in a division ring would be injective. This consequence uses the convention of preserving the input cuts and the complete ranked diagram. It does not require adding implementing graphs of group operators.

## 6. What remains open

The estimates apply to finite observations even when the target graph belongs only to the rank completion. In particular achieving distance $\epsilon$ to a hypothetical scalar with no rational eigenvalue requires $k+1\ge (c/\epsilon)^{1/8}$ distinct signed singleton thresholds. No claim of optimality of this exponent for graph approximation is made. The estimate allows such a graph in the full completion. Exceptional homogeneous tests with $u=\sum_i w_i=0$ spread across incompatible frames also escape the positive lower bound when used as primitive inputs.

As a finite arithmetic check, the determinant in (3), its product evaluation and the dimension fraction in (4) were compared using integer arithmetic on all 4,287 partitions inside the $d$ by $m$ rectangles for $2\le d\le4$, $1\le m\le10$. The summed dimensions equaled $2^{dm}$ in each of the 30 rectangles. These checks are separate from the written proof.
