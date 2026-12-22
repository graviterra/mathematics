# Exact occurrence budgets for rational subspaces and simultaneous approximation

**Graviterra · Gaussian flags and quantitative reconstruction · Written proofs**

Use [the occurrence convention](DEGREE.md) for the hidden scalar $U$. All completed old labels are free. Write $B$ for the old coefficient field, $K=B(t)$, and $[S]$ for a coefficient subspace $S\le K^m$ evaluated at $t=U$. The distance $\rho$ uses modular rank, and $\delta$ is its ordinary vector-space analogue over $K$. Put $D(S)$ equal to the largest degree of the polynomial Plücker coordinates of $S$ after clearing denominators and removing their common polynomial factor. Give the zero subspace degree zero.

**Theorem.** The exact cost of $[S]$ is $D(S)$. In particular the exact cost of the graph of any rectangular rational matrix $F(t)$ is the degree of the list consisting of $1$ and **all square minors of all sizes** of $F$, taken with one common denominator and reduced together.

More strongly, for every $m$-ary relation $R$ of cost at most $h$ there are nested $K$-subspaces $S_i$, at most $m+1$ in number, and weights $p_i\ge0$ summing to one such that
$$
  \sum_i p_i D(S_i)\le h,\qquad
  \sum_i p_i\dim S_i=r(R),\qquad
  \sum_i p_i\delta(S_i,W)\le\rho(R,[W])
                \quad\text{for every }W\le K^m.                 \tag{1}
$$
Every finite mixture of coefficient subspaces satisfying the budget inequality, nested or otherwise, can be realized by one term of cost at most $h$ whose rank and all distances are **exactly** the indicated averages. Here and below $h$ is a nonnegative integer. This strengthens the [unbudgeted flag reduction](GRASSMANN.md) by controlling the cost of the same flag.

For example, given any finite list of targets $W_j$ and a prescribed rank $a\in[0,m]$, form the integer vectors
$$
        (\dim S,\ (\delta(S,W_j))_j),\qquad S\le K^m .
$$
Keep the smallest $D(S)$ for each attainable vector. Minimize any coordinatewise nondecreasing continuous loss of the averaged distances over probability weights on this finite list, with averaged dimension $a$ and averaged degree at most $h$. The resulting minimum is the **exact** minimum over terms of rank $a$ and cost at most $h$. Weighted sums and the largest distance give linear programs. There is no algorithmic claim about recognizing attainable vectors. These conclusions also hold on each positive old central event with normalized ranks. Requiring an approximant to be a total graph is a separate constraint, treated for a class of matrices in [Pole budgets](POLE-BUDGETS.md).

## 1. Polynomial columns

The saturated module $S\cap B[t]^m$ is free over the polynomial PID of rank $r=\dim_K S$. Its quotient in $B[t]^m$ is torsion-free and finitely generated, hence free. Thus each basis matrix $P(t)$ has a polynomial left inverse. By the determinant expansion of the identity, its maximal minors have gcd one. Choose a basis minimizing the sum of the column degrees $\alpha_1,\ldots,\alpha_r$. The leading coefficient vectors are independent. Indeed in a nonzero dependence choose a participating column of highest degree and subtract suitable multiples of other participating columns by powers of $t$ to reduce its degree while keeping a basis. Independence implies that some maximal minor has degree $\sum_i\alpha_i$. All have degree at most this, so
$$
                           D(S)=\sum_i\alpha_i .                  \tag{2}
$$
The exterior coordinates from any two rational bases are proportional, so reduction gives the same degree. For a graph use the rational basis with blocks $I,F$. Its maximal minors give, up to signs, all the minors in the statement.

For each column take an independent unary input, form its chain of successive multiples by $U$ up to the column degree, then take the prescribed old linear combination. Summing these columns gives $[S]$ using $D(S)$ occurrences. A one-column constant needs no occurrence.

## 2. A comparison at several parameters

For $p,q\ge1$ let $t_1,\ldots,t_p,s_1,\ldots,s_q$ be algebraically independent over $B$ and let $E$ be their rational function field over $B$. Work in a ranked extension with this field of scalars acting on all the old labels. Existence and invariance of finite ranks under changes of the independent variables follow from [field extension](LIFTING.md#2-a-field-extension-at-the-level-of-ranks) and [coefficient transfer](VARIABLE.md#2-a-coefficient-calculation-without-conjugators). In particular each substitution of a single variable gives the original ranks. Write $V$ for the unary space here. Let $C$ denote the $q\times p$ Cauchy matrix $C_{ji}=1/(s_j-t_i)$, acting on lists of $m$-tuples. Define
$$
 \begin{aligned}
  H_R&=\{(v_i): v_i\in R(t_i),\quad (Cv)_j\in R(s_j)\},\\
  L_{p,q}(R)&=p\,r(R)-r(H_R).
 \end{aligned}                                                     \tag{3}
$$
Equivalently the latter is the image rank from the source relations into the product of the receiver quotients. The definition uses only distinguished subspaces, with no quotient completion. For $[S]$ we write $L_{p,q}(S)$ and ordinary dimensions over $E$ suffice.

Every term of cost at most $h$ satisfies
$$
                          L_{p,q}(R)\le h.                         \tag{4}
$$
Indeed the [old relation presentation](DEGREE.md#1-converting-a-finite-construction-to-a-single-old-relation) gives $v\in R(t)$ iff $(v,e,te)\in M$ for some $e\in V^h$, with $M$ old. Take the product of the source witness spaces. Imposing $\sum_i e_i=0$ loses at most $h$ rank, including after projection to the $v_i$. On this constraint
$$
                 \sum_i C_{ji} t_i e_i=s_j\sum_i C_{ji}e_i .
$$
The receiver conditions follow from $E$-linearity of $M$. This proves (4).

For a coefficient subspace $S$ one has
$$
              L_{p,q}(S)=\sum_{i=1}^r\min(p,\alpha_i)
                           \quad(q\text{ sufficiently large}).     \tag{5}
$$
To see this, take a polynomial matrix $G(z)$ whose rows are a basis of the annihilator over $B(z)$, clearing denominators, and let $q$ be at least its largest row degree. Use the empty matrix for a zero annihilator. Write source vectors as $P(t_i)u_i$ and form
$$
                     T(z)=\sum_i\frac{P(t_i)u_i}{z-t_i}
                                  \in E(z)^m .
$$
The product $G(z)T(z)$ is polynomial, since every residue vanishes, and each row has degree strictly below the degree of the corresponding row of $G$ unless zero. It vanishes identically iff it vanishes at the $q$ receivers. This reasoning permits the $u_i$ to depend on all receiver variables.

If it vanishes, write $T=P w$. Applying the polynomial left inverse shows that $w$ has only simple possible finite poles $t_i$, with residues $u_i$. Independence of the leading columns implies
$$
        \deg_\infty(Pw)=\max_j(\alpha_j+\deg_\infty w_j)
$$
where degree at infinity means numerator degree minus denominator degree and zero has degree $-\infty$. Since $T$ is strictly proper, $w_j=O(z^{-1-\alpha_j})$ at infinity. Partial fractions give $w=\sum_i u_i/(z-t_i)$ and hence the moments
$$
                   \sum_i t_i^k u_{i,j}=0
                           \qquad (0\le k<\alpha_j).
$$
Conversely these moments make $P(z)\sum_i u_i/(z-t_i)$ strictly proper with the same residues as $T$, giving equality. The independent Vandermonde systems have combined rank $\sum_j\min(p,\alpha_j)$, as claimed. Thus $L_{p,q}(S)=D(S)$ once both sizes are large, proving the exact cost by (4).

## 3. Charging the degree of an entire flag

For clarity we recall the finite-dimensional flag argument of [the Grassmann theorem](GRASSMANN.md#3-the-flag-and-simultaneous-distance-bound). For a relation $T$ in an extension with a coefficient field $E$, set
$$
            d_T(Y)=r(T\cap[Y]),\qquad Y\le E^b.
$$
It is supermodular, with increments between zero and the dimension increment. Starting at $Y_0=0$, successively take the largest strict extension $Y_i$ maximizing the slope
$$
      \lambda_i=\frac{d_T(Y_i)-d_T(Y_{i-1})}
                        {\dim Y_i-\dim Y_{i-1}} .
$$
For existence, take the supremum slope and subtract the numerator from the denominator times this supremum. This gives a nonnegative submodular deficit on the interval. Choose the largest dimension above the bottom at which the deficit approaches zero. A sequence of that dimension approaching zero eventually stabilizes, since otherwise sums of distinct arbitrarily late pairs have larger dimension and arbitrarily small deficit, contrary to the choice after fixing their dimension. Maximizers are closed under sums, giving the largest. The slopes lie in $[0,1]$ and strictly decrease by the weighted-average identity. The process ends at $E^b$. For $0<u<1$ let $Y_T(u)$ comprise the accumulated flag up to the last slope greater than $u$, taking zero if there is none.

For any $Y$ supermodularity bounds
$$
 d_T(Y\cap Y_i)-d_T(Y\cap Y_{i-1})
 \le d_T((Y\cap Y_i)+Y_{i-1})-d_T(Y_{i-1})
 \le \lambda_i\big(\dim(Y\cap Y_i)-\dim(Y\cap Y_{i-1})\big).
$$
Summing gives
$$
        d_T(Y)\le\int_0^1\dim(Y\cap Y_T(u))\,du,
        \qquad r(T)=\int_0^1\dim Y_T(u)\,du .                     \tag{6}
$$
Equality in the first inequality holds at every flag member. Consequently, away from slope values, $Y_T(u)$ uniquely maximizes $d_T(Y)-u\dim Y$. Indeed one must take full dimension increments at slopes above $u$ and zero increments below it.

Two facts let us apply (6) to (3).

* **One copy.** For $R(t_i)$ over $E$ its flag is the flag $S(u)$ of $R$ over $K$ with $t$ replaced by $t_i$. Each canonical maximizer over $E$ is fixed under the field automorphisms fixing $B(t_i)$ by the coefficient rank formula. Its echelon coordinates belong to $B(t_i)$, since translating any of the other independent variables by one fixes only rational functions independent of that variable in characteristic zero. For example a nonconstant rational function with a finite pole cannot be periodic under translation, and no nonconstant polynomial is periodic. The optimization thus agrees with that over $B(t_i)$. The same applies at $s_j$.
* **Direct sums.** The flag of a product of relations is the direct sum of their flags at the same $u$, away from finitely many endpoints. Indeed the unique maximizer is invariant under changing the sign on any one block, so is the direct sum of its block components. On decomposed subspaces the objective adds, proving the assertion.

Apply (6) to $T=\prod_i R(t_i)\times\prod_j R(s_j)$ and the coefficient subspace $Y=\Gamma_C$. The left side is $r(H_R)$, since projection of a graph onto its inputs is injective. The two facts and the equality for ranks in (6) therefore give
$$
                 L_{p,q}(R)\ \ge\ \int_0^1 L_{p,q}(S(u))\,du .   \tag{7}
$$
Since the flag takes only finitely many values, choose common $p,q$ attaining (5) with $p$ at least every column degree used in these values. Combining (4) and (7) proves the budget in (1). The other two conclusions are (6) applied to $R$ over $K$ and the formula for distance. This gives one flag simultaneously for all targets.

## 4. Packing a mixture

Choose complementary old summands $E_i$ of constant local ranks $p_i$ using [old comparison and splitting](COMPLEMENTS.md#5-passing-to-the-whole-chamber). Use each coefficient relation on its own summand. The chain inputs required by Section 1 lie together in
$$
                              \bigoplus_i E_i^{D(S_i)} .
$$
Its constant local rank is at most $h$. Old comparison yields an old injection into $V^h$ with an old inverse on its image. Every old map commutes with $U$ on its domain. Thus encoding the input list, applying $U$ in $h$ slots and decoding the outputs realizes all chain equations at once. The chain variables and their prescribed identifications use only old operations. Every coefficient target splits over the same summands. Its rank and all distances to the constructed relation therefore average with the specified weights.

This yields the finite optimization in the statement. The argument also shows why a central partition of the chamber alone would be insufficient for packing unequal degrees. The fractions of the available slots are used inside every central restriction.

## 5. Exact closure at a fixed budget for invariant relations

For $D_1$ the rank completion over the old labels and $U$, [the invariant-label theorem](ENLARGED-CENTER.md#3-the-center-and-the-invariant-labels) identifies the labels invariant under diagonal old operators as countable measurable pastings of $[S]$. Such a paste has exact cost $\operatorname{ess\,sup}_x D(S_x)$, allowing infinity. For the upper bound, at finite essential supremum put each construction in the fixed-width old relation presentation of Section 2 and paste the old relations. A countable paste is a single old label by completeness. For the lower bound restrict to any positive piece.

Even **limits of cost at most $h$** cannot introduce new invariant labels beyond these. For a fixed coefficient target $[S]$ of degree $d>h$, every term of cost $h$ or less has
$$
                  \rho(R,[S])\ge 1-h/d .
$$
Indeed (1) gives weight at most $h/d$ on $S$ and each other subspace has integer distance at least one. Restrict to a positive piece of degree greater than $h$ to exclude convergence to its prescribed value. More generally, for a measurable coefficient target the best unrestricted distance is the integral of the fixed-target minima above. The lower bound follows on each piece, and the same fixed-width pasting of the old witness relations attains the upper bound.

These are written arguments. The quantitative conclusion uses the one-graph cost model and the old model's internal splitting and scalar extension properties.

## 6. A single retraction preserving every occurrence budget

There is a rank-preserving, order-preserving, nonexpanding retraction of the complete enlarged $m$-ary labels onto a family of finite coefficient flags. It does not increase the least occurrence cost of **any** finite construction. In particular it improves distances simultaneously to all flags in its image. The choice of where to put the successive flag pieces matters here.

Choose one increasing chain of old projections $p_v$, $0\le v\le1$, of constant local profile $v$, with $p_v p_w=p_w p_v=p_{\min(v,w)}$. Start with zero and identity, split each previous difference in half inside its image using old comparison, and continue over dyadic parameters. The resulting commuting chain extends by rank continuity, since the rank of each difference is the absolute difference in parameters. This chain need not consist of central projections.

For any enlarged label $R$, use the flag $S_R(u)$ from (6) on the coefficient lattice over $K$ itself. On each constancy interval $(v,w)$ place $[S_R(u)]$ on the summand $(p_w-p_v)V$ and take the direct sum, denoted $\Pi R$. All scalar coefficient subspaces split over these projections. The flag argument and rank preservation apply to $R$ even without a finite presentation. If $R$ already comes from such a decreasing flag $Z(u)$ on these projections, then
$$
                  d_R(Y)=\int_0^1\dim(Y\cap Z(v))\,dv.
$$
For $u$ in a constancy interval, subtract $u\dim Y$. The part before $u$ is nonpositive, and the part after $u$ at most $\int_u^1\dim Z(v)\,dv$. Both bounds are attained at $Y=Z(u)$. Equality on both sides forces $Y=Z(u)$ by looking immediately before and after $u$. Thus $\Pi$ is a retraction.

If $R\subseteq R'$, the dimension inequality
$$
        d_R(Y)+d_{R'}(Y')\le d_R(Y\cap Y')+d_{R'}(Y+Y')
$$
follows by taking the sum and intersection of the two defining intersections. Apply it to the unique maximizers after subtracting $u$ times the dimension at a common regular value. Uniqueness gives $S_R(u)\subseteq S_{R'}(u)$. Consequently $\Pi$ preserves order. Since it preserves rank, applying it to an intersection proves that it does not increase distance. This uses the [usual flag argument](GRASSMANN.md#4-retraction-onto-flags-and-simultaneous-optimization) with a chain that permits packing locally.

Finally (1) and Section 4 show that $\Pi R$ has cost at most that of $R$ for each finite term. For every decreasing flag $Z$ realized on the fixed projections the exact integer cost is
$$
                   \left\lceil\int_0^1 D(Z(v))\,dv\right\rceil .
$$
The upper bound uses packing, and the lower bound follows from recovery of that same flag in (7). The cost conclusion also applies to images under $\Pi$ of limits of terms of cost at most $h$. Indeed $L_{p,q}$ is continuous for fixed $p,q$ on the completion, using the rank-isometric variable substitutions on finite terms extended by continuity. In (7) the flag argument for a completed $R$ is unchanged, since the automorphisms fixing a single variable preserve its finite approximants in that variable and hence their limit. Thus (4) for all $p,q$ still implies the budget inequality for its flag.
