# The center acts by scalars on the highest-weight components

**Graviterra** · Gaussian flags and reconstruction · Written proof

Let $D$ be the complete generated diagram of the [seven readings](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/SEVEN.md). Work in the original exterior-algebra realization, with $m=2N^4$, $M=\sqrt m$ and depth $N$. Let $A(D)$ be its algebra of total distinguished graphs and $C(D)=Z(A(D))$ the [intrinsic scalar ring](RIGIDIFICATION.md). The old labels here include neither the tensor shear nor a conjugating operator.

**Theorem.** An operator whose graph lies in $D_2$ belongs to $C(D)$ exactly when it has an ambient representative of the form
$$
             2^{-s_N}\bigoplus_\lambda b_{N,\lambda} I_\lambda ,
             \qquad s_N=o(N),\qquad b_{N,\lambda}\in\mathbb Z_2 .   \tag{1}
$$
Here $\lambda=(\lambda_1,\lambda_2,\lambda_3)$ indexes the rational polynomial $\mathrm{GL}_3$-types of the stage tensor space. The scalar is the same on **every** vector of a type, including every multiplicity and all 168 copies. The equality is in limiting normalized rank. Conversely every expression (1) fixes the old predicates by inclusion, whether or not its graph is generated.

One input to the proof is intrinsic in its own right. The normalized highest-weight difference for **each binary plane** has both its upper and lower cuts in the generated diagram. This permits a simultaneous three-coordinate localization in addition to the ambient decomposition by $\lambda$.

The [chamber description](CHAMBER.md) and [fixed-shape theorem](COEFFICIENTS.md) further identify the allowed arrays. A scalar generation question remains. For instance no rational eigenvalue means that for each $q\in\mathbb Q$ the normalized image rank of (1) minus $qI$ is one. The formula alone does not decide which arrays of $2$-adic scalars admit generated graphs.

## 1. Rank conventions and two kinds of commutation

Use the lifted coordinate frame in every summand. Their differing binary labels can first be aligned by an invertible integral lift of each relabeling, since the [change-of-lift estimate](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/DIGITS.md) identifies the resulting cuts in the limit. Work with all 168 copies together.

Write $R_N=\mathbb Z/2^N$, $d_N=168\cdot8^m$ and $\ell_N(B)=\log_2|\operatorname{im}B|$ for a matrix over $R_N$. Normalize by $Nd_N$. All limits use the fixed ultrafilter. A rational matrix over $\mathbb Q_2$ with denominator valuation $o(N)$ acts in the limit by clearing that denominator and then dividing by the resulting central unit. Such a scalar acts invertibly and preserves all ambient labels. This follows by the rank loss bound $s/N$ for multiplication by $2^s$ in unary arity. A change of lattice whose two basis matrices have that denominator bound is an allowed rank isomorphism. Rational identities between these matrices give exact identities in the limit by clearing common denominators. In particular sums of arbitrarily many entries having valuation at least $-s$ have the same lower bound.

By [the ambient graph lemma](ARITHMETIC.md#2-scalar-sequences-and-arbitrary-graphs) it suffices, after multiplying $T\in C(D)$ by a central unit $2^{s_N}$ with $s_N=o(N)$, to work with integral stage matrices. We will do this in the coordinates of Section 2. Write $B$ for the scaled operator. Its graph need not be generated. The following two properties survive this scaling.

1. $B$ commutes with every distinguished projection in $A(D)$ by centrality of $T$.
2. $B$ commutes with every ambient graph-defined operator $P$ carrying each input cut into itself. Indeed $P$ then carries each generated subspace into itself, including the graph of $T$, by the four operations and continuity. The clearing scalar commutes with $P$ by [the ambient center theorem](ARITHMETIC.md).

A useful source for item 2 is the following. In the rational tensor representation take operators of enveloping-algebra degree $o(M)$, allowing arbitrary sums, arbitrary coefficients and arbitrary matrices on multiplicities commuting with $\mathrm{GL}_3$. One may choose different operators on different isotypic components. Require that the **resulting** matrices have denominator valuation $o(N)$ in the original lattice. In any lifted frame a Lie generator changes the count vector by a difference of two unit vectors or by zero. Thus every such operator moves weights by $o(M)$ in that frame. This argument works for every frame because the Lie generators change linearly under conjugation, and multiplicity maps preserve the weights. For a fixed nonconstant score the operator sends a cut with an inward strip deleted into the cut. The strip has vanishing rank by the Gaussian limit. After denominator clearing this proves item 2. Constant cuts impose no condition.

In particular a choice of one such test matrix at each stage gives a commutator with $B$ of vanishing normalized length. For finite sets of such choices with **uniform** degree and denominator bounds, even the stagewise maximum tends to zero, by selecting maximizers.

## 2. Coordinates with logarithmic denominators

We detail the lattice control because a complex representation decomposition alone would be insufficient. Use the rational Gelfand–Tsetlin patterns
$$
  \lambda_1\ge u\ge\lambda_2\ge v\ge\lambda_3,\qquad
  u\ge w\ge v .
$$
The three counts are $w,u+v-w,|\lambda|-u-v$. Each admissible pattern for a type has its full multiplicity space of dimension $m_\lambda$. We use the branching rule and matrix formulas of [Molev, Theorems 2.1, 2.3 and 2.7](https://arxiv.org/pdf/math/0211289#page=11). The lowering construction is rational, or equivalently the projections and pure shifts below construct the rational basis from a highest vector.

The projection to any $\lambda$ has denominator valuation $O(\log(m+1))$ by [the character estimate](RADIUS.md#2-rational-projections-that-survive-the-mixed-characteristic-limit). The same estimate for each $\mathrm{GL}_2$-type $(u,v)$ follows by restriction of the exterior factors to the first two coordinates. Each factor is the exterior algebra on these coordinates tensored with the exterior algebra on the outsider. The count projection for $w$ is integral. These three commuting projections give the pattern projections, with the same order of denominator bound. The estimates hold also for any sum of them. The projections are self-adjoint for the ordinary monomial dot product. For the isotypic projections this follows since the transpose of the representation of a matrix is the representation of its transpose, so the orthogonal complement of an isotypic component is invariant and comprises the other types.

Write $E_{ij}^{(k)}=E_{ij}^k/k!$ for $i\ne j$. These matrices are integral in the tensor lattice since they are the coefficients of the action of the unipotent $1+t e_{ij}$. In the basis $\xi$ of the cited formulas use instead
$$
                            2^{u+v+w}\xi .
$$
This factor is a normalization for **relative** matrix entries. No assumption is made that an individual factor of this size is invertible in the limiting arithmetic.

For two patterns differing only in one coordinate by $k$, the divided power moving that coordinate between them, sandwiched by their pattern projections, has a nonzero coefficient of valuation $O(\log(m+1))$ in absolute value. Here the operators increasing $w$ and increasing either of $u,v$ are $E_{12}$ and $E_{23}$ respectively. Their transposes decrease those coordinates. For verification put
$$
        x=u,\quad y=v-1,\quad (a,b,c)=(\lambda_1,\lambda_2-1,\lambda_3-2).
$$
Before normalization the single-step raising and lowering coefficients for $w$ are $-(w-x)(w-y)$ and $1$. For the coordinate represented by $x$ they are
$$
                -\frac{(x-a)(x-b)(x-c)}{x-y},
                  \qquad \frac{x-w}{x-y},
$$
and likewise interchanging $x,y$ for the other coordinate. Every valid pure path has just one contributing sequence of moves and no zero factors. Each varying linear factor along the path gives $k$ consecutive nonzero integers of size $O(m+1)$, whose product has valuation $k+O(\log(m+1))$ by the factorial digit-sum formula. Before division by $k!$ the raising path has valuation $2k+O(\log(m+1))$ and the lowering path $O(\log(m+1))$. Division subtracts $k+O(\log(m+1))$ and the basis normalization removes precisely the remaining linear term.

These bounds give an actual lattice model. In each $\lambda$ take the saturated intersection of the original lattice with the base pattern space at $(u,v,w)=(\lambda_1,\lambda_2,\lambda_1)$. Choose an integral basis there. Identify it with any other pattern space by normalized pure moves, dividing by the indicated nonzero coefficients. At most five moves connect any two patterns. Increase $u$ and decrease $v$ to contain both intervals, adjust $w$, then adjust $u,v$ to their targets. The cited matrix formulas ensure these identifications are the same on each copy of the irreducible. Both the forward maps and their inverses on the corresponding pattern spaces extend, by the projections, with denominator valuation $O(\log(m+1))$. Taking the sum of the maps from the base lattices and the tuple of reverse maps into those lattices gives two inverse basis matrices of that same denominator order. For the reverse bound, saturation says that a vector in the base space with integral ambient entries has integral coordinates in the chosen base lattice. This establishes the claimed integral control in both directions.

We may therefore work on an ordinary direct sum of free $R_N$-modules indexed by the patterns and multiplicities. The matrix of $B$ may be taken block diagonal by $\lambda$. To justify this even for rank limits, every finite term on the input cuts is represented by a direct sum by $\lambda$, since the isotypic decomposition respects all count spaces in every frame. The decomposed lattice may be used here by the two denominator bounds, transporting each cut and its complementary projection. Sums, intersections and integral matrix operations on the copies retain the block form, and rational operations are obtained by clearing fixed denominators. The rank closure of such direct sums still admits representatives of this form by the diagonal selection on Cauchy subsequences. Apply the ambient graph lemma blockwise to this representative of $G_T$. The proof there uses the total first-projection defect to choose one small denominator and can diagonalize each block separately. Hence the integral matrices for $B$ have the asserted form. Choose the common denominator exponent **before** using the different orderings of the three coordinates. The finitely many pattern lattices are related by basis changes with inverse costs also $O(\log(m+1))$. Increasing the exponent by a common such bound lets the same scaled operator be used in each ordering.

## 3. The plane radius is generated

In a frame $(p,q,r)$ let $s=p+q$ over the binary field. The angular score for $(p,q)$ is $A_p-A_q$, of value $2(2w-u-v)/M$ on the pattern. Put $z=2(u-v)/M$. In a fixed pair type $(u,v)$ the angular factor is
$$
                     \operatorname{Sym}^{u-v}\langle X,Y\rangle
                              \otimes\det^v ,
$$
and $w-v$ is the exponent of $X$. The ordinary monomial basis can be used here with logarithmic denominator cost. Indeed moving $w$ down from $u$ by a divided power in this basis has coefficient $\binom{u-v}{u-w}$ of valuation $O(\log(m+1))$, compared with the bound in Section 2.

Fix $a\ge0$. Partition a bounded interval of the angular axis into bins $I$ of width at most $\delta$. Write $V_I$ for the corresponding bin in the $(p,q)$ frame. Let $U_s(-a)$ be the upper angular cut of the $(s,q)$ frame at $-a$. Use the lift $s=X+Y$. On each pair type its cut is divisibility by
$$
              (X+Y)^k,\qquad k=\max\left(0,\left\lceil
                          \frac{u-v-aM/2}{2}\right\rceil\right).
$$
Thus $\sum_I(V_I\cap U_s(-a))$ contains all the included angular bins on types with $z\le a$. On types with $z>a+\delta$ it vanishes. Indeed each bin uses at most $\delta M/4+1$ consecutive exponents, and after removing the common monomial the remaining degree is below $k$. Divisibility forces zero also over $R_N$. Modulo $(X+Y)^k$ neither $X$ nor $Y$ is a zero divisor, as one sees in the coordinates $X,X+Y$ by the filtration in powers of $X+Y$. A polynomial of total degree below $k$ in the principal ideal is zero. The determinant twist does not alter the angular comparison.

Let the bounded interval exhaust the axis and let $\delta$ tend to zero. The angular tails vanish by the Gaussian law. The $z$-law has no atoms by [the two-coordinate version of the highest-weight distribution](RADIUS.md#3-the-distribution-of-the-summands). Thus the sum converges to the entire summand $z\le a$, proving generation.

Its orthogonal complement is generated too. Stage annihilation under the monomial pairing exchanges sums and intersections, is a rank isometry, and exchanges matrix images with inverse images by transpose. These identities follow over $R_N$ by elementary divisors and the perfect pairing. On a weighted cut it gives the opposite cut in the dual lifted frame, with a null boundary for nonconstant scores. Consequently annihilation preserves $D$. The self-adjointness from Section 2 identifies this complement with $z>a$.

In particular $B$ commutes with both radius projections. It also commutes with the ordinary coordinate and plane-total projections. The radius and plane total give the two normalized coordinates $(2u-m)/M,(2v-m)/M$ by addition and subtraction. Rectangular grids approximating their half-planes give their cut projections in $D$, since their boundary laws are continuous by the same two-coordinate distribution. Together with $w$ this gives all fixed rectangular bins in the three normalized pattern coordinates.

## 4. Local tests force scalar matrices inside small boxes

Write $\eta=O(\log(m+1))$ for a nonnegative denominator exponent, allowing different absolute constants at different occurrences. Choose integer box side lengths $k=k_N=o(M)$ tending to infinity sufficiently slowly in **resolution** that $B$ differs by vanishing normalized length from a matrix $B^0$ block diagonal on the intersections of $\lambda$ with the $(u,v,w)$ boxes of side $k$. To see the choice precisely, first take fixed integer $j$ and side $\lfloor M/j\rfloor$ on a fixed bounded region around the centered counts. By Section 3, $B$ commutes in the limit with each of finitely many bin projections, so deleting off-diagonal blocks there costs zero in the limit. Treat the outside as a discarded tail. Let the region grow and $j$ increase along a diagonal sequence, using tightness of the three coordinates and the fixed-grid assertions. Now $k/M\to0$ and we can require $k\to\infty$. The boxes are in the original integer coordinates, starting at the common center $m/2$ in each coordinate.

Discard boxes where the entire $u$ interval and the $v-1$ interval are not separated by at least $10k$. Their total rank tends to zero since on those boxes $u-v=O(k)$ and $|2w-u-v|\le u-v$. The angular score has a continuous law. A remaining block includes all multiplicity coordinates of all valid patterns in its box for that $\lambda$.

**Local matrix claim.** There is a finite additive subgroup of integral stage matrices, all of which satisfy the uniform invisibility test of Section 1, whose compressions to *each* remaining block contain $2^\eta$ times all integral matrices on the block. Each of the matrices preserves $\lambda$ and moves each pattern coordinate by at most a fixed multiple of $k$. No simultaneous independent assignment on different blocks is needed.

To prove the claim, first isolate any pattern in the box by a polynomial diagonal operator on the box and its immediate neighborhood. The symmetric polynomials in $x=u,y=v-1$ of degree $h$ are available in enveloping degree $O(h)$. Indeed $x+y=E_{11}+E_{22}-1$ and
$$
                      xy=E_{11}(E_{22}-1)-E_{21}E_{12}
$$
on these patterns by the formulas of Section 2. The coordinate $w$ is $E_{11}$. These commuting elements realize the elementary symmetric polynomials and $w$.

Enlarge each box interval at each end by $2k$ integers. The enlarged $x,y$ intervals are disjoint. For $a$ in their union $J$ take the ordinary Lagrange polynomial
$$
                     l_a(t)=\prod_{j\in J\setminus\{a\}}
                                    \frac{t-j}{a-j}.
$$
On every integer in the entire stage count range, $l_a$ has valuation at least $-\eta$. For the denominator, the products over each of the two consecutive intervals, omitting the index $a$, have total valuation $|J|-1+O(\log(m+1))$ by factorials. For a nonzero numerator the same estimate holds by splitting into at most three consecutive runs of nonzero integers. This proves the uniform bound, which also applies to the one-interval Lagrange polynomial for $w$.

For the desired pair $(a,b)$ use $l_a(x)l_b(y)+l_b(x)l_a(y)$ and multiply by the corresponding polynomial for $w$. On the enlarged box it is the desired single-pattern projection, since the two intervals are disjoint. Everywhere its matrix entries have valuation at least $-\eta$, and its degree is $O(k)$.

To realize a matrix unit between any two valid patterns in the box, first isolate the source, then perform the bounded list of pure divided-power moves in Section 2, applying a fresh local isolator after each move. The pure path stays inside the original box. Every intermediate competing output from the correct input of one move lies in the enlarged box, as each step of that move changes one coordinate by one. Thus the isolators give the required unit after division by the pure coefficients. All the factors have global denominator cost at most $\eta$ each and there are boundedly many, so the resulting cost is still $O(\log(m+1))$. Arbitrary multiplicity matrix units are allowed by Section 1. Restrict to the one $\lambda$ as needed. Clear a common power $2^\eta$ and take the additive span modulo $2^N$ over all these choices. Every sum has the same bandwidth, denominator and degree bounds before clearing. This proves the claim.

**Apply the commutator estimate.** Denote this subgroup by $\mathcal B_N$. For $P\in\mathcal B_N$, the normalized length of $[B^0,P]$ tends to zero uniformly, by Section 1 and the approximation to $B$. The sum of lengths of its diagonal box compressions also tends to zero after normalization. Indeed color the boxes by their three indices modulo a sufficiently large fixed integer. Within one color the compression is block diagonal by the bandwidth bound. Different $\lambda$ never interact. The sum is bounded by the fixed number of colors times the full length.

Take $P$ uniformly random, and write $P_I$ for its compression to a block $I$ of size $d_I$. The marginal law is translation invariant under $2^\eta C$ for any integral matrix $C$ on $I$. Thus for $B_I=B^0|_I$ and independent uniform $C$,
$$
 \begin{aligned}
  2\mathbb E\ell_N([B_I,P_I])
    &\ge\mathbb E\ell_N([B_I,2^\eta C])\\
    &\ge\min_b\ell_N(B_I-bI_{d_I})-\log_2(N+1)-\eta d_I .
 \end{aligned}
$$
The first line uses subtraction of two identically distributed commutators. The second uses [the random commutator bound](ARITHMETIC.md#3-a-finite-quantitative-test-for-a-scalar) and the loss from multiplication by $2^\eta$. Sum over the blocks and divide by $Nd_N$. Both error terms tend to zero since there are at most $d_N$ nonempty blocks. This proves that $B$ can be represented in the limit by a diagonal matrix
$$
                         b_{\lambda,u,v,w} I_{m_\lambda} .         \tag{2}
$$
The dependence on $N$ in these entries is suppressed. We will next eliminate the three lower labels.

## 5. Removing the angular coordinate

For scalars modulo $2^N$ put
$$
                  d(b,c)=1-\min(N,v_2(b-c))/N .
$$
Normalized rank distance between two diagonal matrices is the average of $d$ over the diagonal entries. In this section a fiber is a fixed $(\lambda,u,v)$, and the angular index $w$ runs over the consecutive integers $[v,u]$. Sums over fibers count multiplicity $m_\lambda$.

**Small shifts.** For $0\le h=o(M)$, the integral divided power $E_{12}^{(h)}$ is an invisible test by Section 1. Its nonzero entries move $w$ to $w+h$ with valuations bounded in absolute value by $\eta$ in these coordinates. Clearing the possible logarithmic denominator costs $o(1)$ in normalized rank. Commuting with (2) yields
$$
        D_N(h)=\frac1{d_N}\sum_{\text{fibers}}\sum_{w=v}^{u-h}
                          d(b_w,b_{w+h})\longrightarrow0 .
$$
Indeed this is a partial weighted permutation matrix, so the ranks of the individual entries add, up to the logarithmic loss. Consequently
$$
             \lim_{\delta\downarrow0}\lim_{\mathcal U}
                \max_{0\le h\le\delta M}D_N(h)=0                  \tag{3}
$$
by diagonal selection, since otherwise there would be a violating sequence $h=o(M)$.

**Large transfers.** Use the ordinary symmetric-power coordinates of Section 3 on each fiber, which leave the diagonal scalars unchanged. For fixed count threshold $r$ let $P_r$ select $w<r$ and put $Q_r=gP_rg^{-1}$, where $g$ sends $X$ to $X+Y$ and fixes $Y$. For thresholds converging on the normalized scale to any fixed real value this is a distinguished projection. It is obtained from the opposite signs in the changed binary frame. Hence $B$ commutes with $Q_r$ in the limit.

Consider two disjoint intervals of the same length $l$ in a fiber, a lower interval of rows $i=w-v$ and an upper interval of columns $j=w-v$, separated by $r'=r-v$. Thus $i<r'\le j$. The submatrix entries are
$$
 (Q_r)_{ij}=(-1)^{j+r'-1}
             \frac{j!}{i!(r'-1-i)!(j-r')!(j-i)} .
$$
This follows by expanding $gP_rg^{-1}$ and summing alternating binomial coefficients. The matrix is integral. Its determinant is nonzero and has valuation $O(l\log(m+1))$. To see this, the factorial row and column factors contribute $O(l\log(m+1))$ by cancellation of the linear terms in factorial valuations up to $O(l)$. The remaining Cauchy determinant is, up to sign,
$$
       \frac{\prod_{i<i'}(i'-i)\prod_{j<j'}(j'-j)}
                   {\prod_{i,j}(j-i)}.
$$
This identity follows by clearing the denominator and factoring the two alternating Vandermondes, with the constant determined successively by a coincident row and column argument. Each numerator Vandermonde has valuation $\sum_{h=1}^{l-1}v_2(h!)$, and for each fixed $i$ the denominator involves $l$ consecutive nonzero integers. The quadratic terms cancel, proving the bound. Thus for scalars $b,c$ the normalized-by-$N$ length of $(b-c)$ times this square block is at least
$$
                  l\,d(b,c)-O(l\log(m+1)/N)                      \tag{4}
$$
by elementary divisors.

**Averaging the transfers.** Fix $R>0$, restrict to fibers with both normalized endpoints in $[-R,R]$, and use a common grid of intervals of length $l=\lfloor\delta M\rfloor$, based at $m/2$. Keep only whole intervals in each fiber. The discarded endpoint fraction tends to zero as $\delta\downarrow0$, since fibers shorter than $\sqrt\delta M$ have vanishing mass in this limit by the continuous radius law. Longer fibers lose at most $2\sqrt\delta$ of their mass. The excluded large-endpoint tails tend to zero as $R\to\infty$.

On each kept interval choose a representative value $b_I$ among its entries minimizing the sum of distances from the entries. The total distance cost divided by $d_N$ is at most $2\max_{h\le l}D_N(h)$, by averaging the choice over the interval and grouping pairs by their difference.

For each fixed pair $I<J$ of grid intervals, choose $r$ at their common separating gap. Compress $[B,Q_r]$ to rows in $I$ and columns in $J$, keeping just fibers containing both intervals. In the diagonal representative this compression is a direct sum over fibers and its normalized length tends to zero. Replacing $b_w$ on these two intervals by the representatives changes its length, divided by $N$, by at most the sum of the two interval distance costs. Indeed $Q_r$ is integral in this basis and each changed factor is a diagonal matrix. Apply (4) to the resulting blocks.

For precision, in a fiber with $q>0$ kept intervals, the cost of replacing their representatives by a single one is at most
$$
                        \frac{2l}{q}\sum_{I<J} d(b_I,b_J)
$$
by averaging. Inserting the preceding bounds and summing over fibers charges each original interval cost at most twice. The determinant errors are bounded after division by $d_N$ by $O(\log(m+1)/N)$, since the weights $1/q$ compensate for the number of partners. The commutator terms vanish for fixed $R,\delta$ since there are only finitely many grid pairs, and dropping the weights $1/q\le1$ only enlarges their nonnegative sum. By (3), letting $\delta$ decrease and then $R$ increase shows that the best error from a scalar per fiber tends to zero. Thus (2) may be replaced by
$$
                           b_{\lambda,u,v} I .                    \tag{5}
$$

The argument so far applies to every ordering of the three coordinates. In particular (5) in the ordering with the pair $(2,3)$ shows that $B$ commutes with **every** divided power $E_{23}^{(h)}$, even for macroscopic $h$ depending on $N$. Indeed on that decomposition the whole pair representation preserves each fiber and (5) is scalar there. These divided powers are integral in the tensor lattice.

## 6. Removing the remaining two pattern coordinates

Return to the ordering $(1,2,3)$. In the matrix of $E_{23}^{(h)}$, a pattern $(u,v,w)$ can go only to $(u+j,v+h-j,w)$ for $0\le j\le h$. For the extreme shifts $j=h$ and $j=0$, every valid target has the pure coefficient of Section 2. That coefficient has valuation bounded by $\eta$ in absolute value, and the whole matrix has denominator at most $\eta$ by the two changes of lattice.

For fixed $\lambda,w,u+v$ and each source with valid pure $u$-shift, select that source column and the corresponding target row, ordering by $u$. The resulting square submatrix is triangular, since no output has $u$-increase exceeding $h$. For the pure $v$-shift select its corresponding target rows instead. The resulting submatrix is triangular in the other direction. The same holds for their commutators with (5). For fixed $h$, distinct groups $(\lambda,w,u+v)$ have disjoint input and disjoint output groups. The length of the image of a triangular matrix is at least the sum of the lengths of its diagonal entries, by successively projecting to the first available output row and using the remaining inputs in that projection's kernel.

Clear the common denominator and apply these two tests. Since commutation holds for every sequence $h$, the following bounds hold uniformly in $h\ge0$,
$$
 \begin{aligned}
  \frac1{d_N}\sum_{\lambda,u,v}m_\lambda
       (u-v+1)d(b_{uv},b_{u+h,v})&=o(1),\\
  \frac1{d_N}\sum_{\lambda,u,v}m_\lambda
       (u-v-h+1)d(b_{uv},b_{u,v+h})&=o(1).
 \end{aligned}                                                     \tag{6}
$$
Here $b_{uv}=b_{\lambda,u,v}$ and the sums require valid pair labels on both sides. The factors count the common allowed values of $w$. The loss from the coefficients and clearing is $O(\log(m+1)/N)$. Equivalently each edge in a coordinate direction has the smaller of the two endpoint weights $u-v+1$.

We finish with a weighted rectangular averaging argument. Fix $0<\epsilon<R$ and retain types with both consecutive gaps of $\lambda$ between $\epsilon M$ and $RM$. The discarded rank can be made arbitrarily small by taking $\epsilon$ small and $R$ large by [the chamber density](RADIUS.md#3-the-distribution-of-the-summands). In each retained type the pair labels form the full rectangle
$$
           U=[\lambda_2,\lambda_1],\qquad V=[\lambda_3,\lambda_2]
$$
in integers, with weights $p(u,v)=u-v+1$. Choose $a$ uniformly on the upper half of $U$ and $b$ independently on the lower half of $V$. Compare $(u,v)$ to $(a,b)$ along $(u,v),(a,v),(a,b)$. The weights of both intermediate and final points are at least $\epsilon M/2$, and all weights are at most $2RM+1$. Thus each step can use the smaller endpoint weight at a cost bounded by a constant depending only on $\epsilon,R$.

For the first step average over $a$. Its contribution to the sum with weights $p(u,v)$ is at most a constant times $1/M$ times the sum of all weighted horizontal distances in that type. For the second step, summing first over the original $u$ gives at most $RM+1$ repetitions and averaging over $a,b$ divides by at least $(\epsilon M/2)^2$. This bounds the contribution by a constant times $1/M$ times the sum of all weighted vertical distances. Multiply by the multiplicities and sum over types. All the distances just used are covered by (6) with $h\le RM$, counting either orientation at most twice. The normalized bound is therefore $o(1)$ for fixed $\epsilon,R$. Choosing a minimizing common scalar on each type and removing the truncation proves (1).

Conversely each type commutes with the action and preserves every frame count space in the sense of its projection. A scalar on that type preserves the corresponding cut summands. This is valid in the limit by the denominator estimates, so every array (1) carries the old labels into themselves. A generated graph of this form belongs to $C(D)$. This completes the proof. ∎

## 7. The residual arithmetic condition

For a nonzero polynomial $P\in\mathbb Q[X]$ of degree $e$, put
$$
             a_{N,\lambda}=2^{s_N e}P(2^{-s_N}b_{N,\lambda})
$$
and clear any fixed rational denominators. Exact image rank is
$$
 \operatorname{rk}P(T)=1-
   \lim_{\mathcal U}\sum_\lambda
       \frac{\dim I_\lambda}{d_N}
       \frac{\min(N,v_2(a_{N,\lambda}))}{N}.
$$
Here $\dim I_\lambda$ denotes the ordinary full dimension of the isotypic component and zero coefficients have infinite valuation. Thus an intrinsic copy of $\mathbb Q(t)$ exists precisely if there is an array (1) whose graph is generated and whose displayed valuation loss vanishes for every nonzero rational polynomial. For the weaker question of a graph without rational eigenvalues it suffices to test $P=X-q$. Strict rank and the graph criterion convert zero loss to invertibility. Every assertion about membership in the generated center transports to every faithful realization.

This argument reduces the search from arbitrary operator matrices to one scalar per highest weight. The generation condition is essential. For example a constant $2$-adic transcendental scalar works in the full ambient table without establishing generation here. This is a written proof with classical representation-theoretic inputs. There is no kernel check of the reduction.
