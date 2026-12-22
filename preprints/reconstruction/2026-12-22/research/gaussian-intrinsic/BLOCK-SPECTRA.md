# Exact error curves for countable old decompositions

**Graviterra · Gaussian flags and quantitative reconstruction · Written proofs**

Use the old diagram $D$, the distinguished shear $t=U$ and $D_1$ from [the polynomial section theorem](POLYNOMIAL-SECTIONS.md). Take a finite or countable family of mutually orthogonal old idempotents $q_j$ summing in rank to the identity, with profiles $w_j(x)=r_x(q_j V)$. These need not be central. For scalar functions $f_j\in B(t)$, of degrees $d_j\ge0$ with constants given degree zero, consider the total operator
$$
                         F=\sum_j f_j(t) q_j .
$$
The series converges in operator rank, since each term has image in the corresponding old summand. For each positive integer $n$ define
$$
                 g_x(n)=\sum_j w_j(x)\min(n,d_j),\qquad
                 E_h(x)=\sup_{n\ge1}\frac{g_x(n)-h}{n}.
$$
The latter is nonnegative since $g_x(n)\ge0$. Use one occurrence per copy of the graph of $t$, with arbitrary old labels free.

**Theorem.** The exact cost of the graph $G=\Gamma_F$ and its best approximation by **any** binary relation of cost at most $h$ are
$$
  \operatorname{cost}(G)=
          \left\lceil\operatorname*{ess\,sup}_x\sum_j w_j(x)d_j\right\rceil ,
 \qquad
       \min_{\operatorname{cost}(R)\le h}\rho(G,R)
                    =\int_X E_h(x)\,d\mu(x).                      \tag{1}
$$
The minimum is attained by a subrelation of $G$. If the pole divisors of the $f_j$ are linearly ordered by inclusion with multiplicities, then
$$
       \min_{\operatorname{cost}(\Gamma_T)\le h}\ell(T-F)
                    =\int_X E_h(x)\,d\mu(x),                      \tag{2}
$$
where $T$ must be total and $\ell$ is operator image rank. In particular (2) holds for all sequences of powers of the shear. The equality can fail without the order condition. For example split the unary space into two old halves and use $t$ on one half and $t^{-2}$ on the other. At budget zero the integral is one, while the [two-block construction](FEEDBACK.md) on these halves gives error $3/4$. In all cases the integral in (2) is an upper bound on the optimal total error.

The difference from [measurable central choices of a scalar](DEGREE.md#5-exact-separation-between-three-coefficient-rings) is that the degrees here are averaged within each central restriction. A single finite construction can have unbounded degrees on old summands of decreasing sizes.

## 1. A finite comparison giving the lower bound for arbitrary relations

Use the [Cauchy comparison](OCCURRENCE-FLAGS.md#2-a-comparison-at-several-parameters) with $n$ senders and $n$ receivers algebraically independent over $B$. It extends continuously to any rank limit, since the substitutions are rank isometries on finite terms and each displayed finite lattice operation is continuous. Denote the resulting local rank by $L_{n,n}(R)$. For any two binary labels $G,R$,
$$
                      L_{n,n}(G)\le L_{n,n}(R)+n\rho_x(G,R).      \tag{3}
$$
Indeed first restrict the $G$ sender spaces to the intersections with those of $R$. The loss is at most $n(r_x(G)-r_x(G\cap R))$. Replacing the receiver quotients by those for $R$ costs at most $n(r_x(R)-r_x(G\cap R))$, by passing through the quotient by the intersection. Enlarging the sender spaces to those of $R$ proves (3).

On one scalar graph of degree $d$, the comparison rank is $\min(n,d)$. To see this, the matrix in the comparison, after identifying graph inputs and quotient outputs with unary slots, has entries
$$
                    \frac{f(z_i)-f(s_j)}{s_j-z_i}
$$
for sender parameters $z_i$ and receiver parameters $s_j$. For $n$ senders and sufficiently many receivers its rank is $\min(n,d)$ by [the polynomial moment calculation](OCCURRENCE-FLAGS.md#2-a-comparison-at-several-parameters). A nonzero minor witnessing this uses at most $n$ receiver rows. Relabeling those independent variables into the first $n$ receiver slots preserves the minor, giving the same rank at $n$ receivers. The constant case gives zero.

The graph $G$ and all its substitutes split over the $q_j$. On each summand the scalar matrix calculation scales by its profile, by invertible scalar elimination. Add the ranks over a finite list of summands and pass to the limit using the rank bound on the remaining tail. Thus $L_{n,n}(G)=g_x(n)$. A competitor $R$ of cost at most $h$ has $L_{n,n}(R)\le h$ locally. Formula (3) proves the distance lower bound in (1), and with $R=G$ it gives the cost lower bound on letting $n$ grow.

## 2. Retaining the cheapest pieces

Within each central restriction retain all degree-zero pieces, then the smallest positive degrees first, cutting at the budget $h$. Equivalently choose measurable $0\le v_j(x)\le w_j(x)$, with $\sum_j d_j v_j\le h$, to maximize the retained weight. Group equal degrees before applying [the selection identity](DIRECTED.md#4-selecting-and-packing-the-optimal-pieces), then distribute the selected profile within each degree in enumeration order. The discarded profile is exactly $E_h(x)$.

Choose old summands of profiles $v_j$ inside the corresponding $q_jV$, with old relative complements. On the selected summands use the original scalar graphs. Either keep just these graph pieces, or extend by zero on the omitted summands for a total competitor. For each finite cutoff all required chains fit in $h$ slots by [old comparison and packing](OCCURRENCE-FLAGS.md#4-packing-a-mixture), since the weighted local cost is at most $h$. The labels over successive cutoffs converge by the tail profile bound, and [closedness at a fixed cost](POLYNOMIAL-SECTIONS.md) gives a finite construction for the limit. The subrelation has distance equal to the discarded mass, and the total competitor has difference rank at most this mass. If the whole weighted cost fits, this also constructs $G$ itself. This proves (1) and the upper bound in (2).

## 3. Total competitors and a shared pole calculation

Fix $h$ and a total competitor $T$. Truncate $F$ to finitely many summands, using zero elsewhere, and call the result $F_N$. For any finite list of points $a$ on the projective line over an algebraic closure and nonnegative multiplicities $b_a$ of positive sum $n$, one has
$$
         h+n\ell_x(T-F_N)
                 \ge \sum_{j\le N}w_j(x)
                            \sum_a\min(b_a,d_{aj}),              \tag{4}
$$
where $d_{aj}$ is the pole order of $f_j$ at $a$. Here is why [the truncated polynomial calculation](POLE-BUDGETS.md#2-simultaneous-evaluation-on-truncated-polynomial-rings) applies even with these old idempotents as coefficients.

Make a single fractional linear change moving infinity off the selected points and the finitely many poles. On the $j$-th summand take the column $(Q_j,Y_j)^{\mathsf T}$ of coprime denominator and numerator after the change, using $(1,0)^{\mathsf T}$ off the retained summands. The resulting stacked old polynomial pair $(Q,Y)^{\mathsf T}$ has a polynomial left inverse by combining the Bézout identities on the summands. At the matrix $J$ of multiplication by the variable modulo $\prod_a(z-a)^{b_a}$, the input map $Q(J)$ has rank
$$
                    n-\sum_{j\le N}w_j(x)\sum_a\min(b_a,d_{aj})
$$
by ordinary scalar elimination on each block. All the other steps of the truncated calculation use only the polynomial left inverse, scalar linearity and the generic rank of the competing graph. Explicitly, impose the graph parametrization $(Q(J)u,Y(J)u)$ in the old witness relation of $T$, with the state constraint $g=Jv$. The solution rank is at least $n(1-\ell_x(T-F_N)+w)$ by generic triangular perturbation and specialization, where $w$ is the local generic witness rank over input and output zero. The kernel of projection to $Q(J)u$ has rank at most $nw+h$, by the single-column change from $J$ to a companion with distinct generic roots and single-valuedness of $T$. Subtracting gives (4).

Now fix an index $i$ with $d_i>0$ and use $b_a=d_{ai}$ so $n=d_i$. By nested pole divisors the inner sum on the right of (4) is $\min(d_i,d_j)$. Taking $N\to\infty$ gives
$$
                    \ell_x(T-F)\ge\frac{g_x(d_i)-h}{d_i}.
$$
This limit also holds locally since the difference profile of a truncation is at most the omitted sum of the $w_j$. The bounds at these positive degrees suffice. Whenever the budget cuts a degree short, that degree attains the supremum in $E_h$ by the selection identity. If the entire list fits then $E_h=0$. This proves (2).

## 4. Which rates occur?

For constant profiles and degrees $d_j$ the possible functions $g(n)$ in this class, extended by $g(0)=0$, are exactly the nonnegative nondecreasing concave sequences with first increment at most one and $g(n)/n\to0$. Indeed their increments are precisely the tails $\sum_{d_j\ge n}w_j$. Conversely take these tails to be the increments of any such sequence. Their successive differences are the masses at positive integer degrees and the remaining mass is at degree zero. Old splitting gives a partition with these constant profiles, and taking powers $t^j$ realizes both exact error formulas.

Three consequences illustrate the scale of these formulas.

* For $w_j=2^{-j}$ and $d_j=j$ over $j\ge1$, the exact cost is two despite arbitrarily large degrees.
* For $w_j=2^{-j}$ and $d_j=2^j$, the cost is infinite and both errors equal $2^{-h}$ at every integer budget $h$. The first $h$ blocks each cost one and have total weight $1-2^{-h}$.
* Given any nonnegative sequence $a_h\to0$, there is a single such graph for which both errors are at least $a_h$ for every sufficiently large integer $h$. Choose strictly increasing positive integers $N_j$ with $a_h\le2^{-j-1}$ for $h\ge N_j$. Use weights $2^{-j}$ and increasing integer degrees $d_j\ge2^{j+1}N_{j+1}$. For $N_j\le h<N_{j+1}$ the term of the supremum at $n=d_j$ gives $E_h\ge2^{-j}-h/d_j\ge2^{-j-1}$.

In all these examples the graph is both an increasing rank limit of finite subrelations and a decreasing rank limit of finite superrelations. For the former restrict the domain to finite initial sums of summands, and for the latter impose the equation only after projection onto such an initial sum. Thus even vanishing loss in both directions of [the directed approximation theorem](DIRECTED.md) does not give a uniform rate of approximation.

These are written proofs, including the total-map bounds against unrestricted old operator coefficients in a finite term.
