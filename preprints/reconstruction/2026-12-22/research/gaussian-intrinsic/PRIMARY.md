# One hidden operator is classified by its polynomial kernels

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $D$ be the completed Gaussian diagram, $A$ its old graph algebra, $B$ its [countable coefficient field](DEPTH.md), and $(X,\mu)$ the [old chamber](CHAMBER.md). A label has rank $r$ and old labels have local rank $r_x$. Use any complete strict ranked extension with the same old diagram and a distinguished graph of a total operator $T$ preserving every old label by inclusion on tuples. Equivalently $T$ commutes with all old graph maps, by [old complements](COMPLEMENTS.md). The new graph need not be invertible and need not generate a field.

There are two classifications.

* **Ranked diagram.** Record the ranks of $\ker p(T)^j$ on old central events for all monic irreducibles $p\in B[t]$ and $j\ge1$. These numbers determine every finite construction over $D$ with the graph named, and hence the completed ranked diagram. They are equivalent to a measurable probability distribution on a countable set, as described below. Every such distribution occurs in the original full arithmetic table.
* **Actual conjugacy on the original arithmetic function space.** For $T,T'$ with graphs in the full arithmetic table, a rational bijection fixing all old labels on tuples conjugates $T$ to $T'$ exactly when the two distributions have the same **supports almost everywhere**, label by label. There is no requirement on the positive weights. Distinguishing these assertions is essential because a bijection fixing the old diagram need not preserve ranks of new labels.

These extend the [generic conjugacy theorem](CONJUGACY.md) and the [two-companion law](RESIDUE-TESTS.md).

**Relation to prior work.** On the scalar polynomial ring $B[t]$ the decomposition into a generic rank and normalized ranks modulo powers of irreducibles is the Dedekind-domain theorem of [Jaikin-Zapirain and López-Álvarez, Theorem 3.5](https://arxiv.org/pdf/2012.15844#page=15). The argument below transfers those same weights to pencils with arbitrary old graph coefficients and old domains, then to all finite-arity labels. It also constructs the distributions in the original arithmetic table and handles actual conjugacy there. The proof derives the needed scalar decomposition directly.

## 1. The distribution and the rank formula

For an old central event $z$ write $zV$ for its image. Let $K_{p,j}=\ker p(T)^j$, $K_{p,0}=0$. Define functions $w_{p,j}\in[0,1]$ by
$$
             r(zK_{p,j})=\int_z w_{p,j}(x)\,d\mu(x).
$$
All $K_{p,j}$ are stable under old operators. The displayed set function is additive and dominated by $\mu$, hence has the indicated density. Set
$$
 \begin{aligned}
     b_{p,j}&=w_{p,j}-w_{p,j-1},\\
     \lambda_{p,j}&=j(b_{p,j}-b_{p,j+1}),\\
     \lambda_\infty&=1-\sum_p\lim_{j\to\infty}w_{p,j}.
 \end{aligned}                                                   \tag{1}
$$
The $b_{p,j}$ are nonnegative and decreasing for fixed $p$, since $p(T)$ induces injections $K_{p,j+1}/K_{p,j}\to K_{p,j}/K_{p,j-1}$, also on every event. These statements about quotients just use ranks of the two subspaces and rank-nullity. Distinct primary kernels sum directly by Bezout. Therefore the nonnegative $\lambda$ sum to one, using $j b_{p,j}\to0$ for a summable decreasing sequence. Conversely
$$
          w_{p,j}=\sum_{i\ge1}\lambda_{p,i}\min(1,j/i).           \tag{2}
$$
All these identities hold off a common null set by countability.

For a finite term $P$ using old parameters and the one operator graph, define $R_{p,j}(P,x)$ by the old companion test of $p^j$ as in [the arithmetic scalar calculation](RESIDUE-TESTS.md). That is, repeat every old label on $j\deg p$ copies, substitute multiplication by $t$ on $B[t]/(p^j)$, take the local old rank and divide it by $j\deg p$. Let $R_\infty(P,x)$ be the generic rank profile given by the original shear $U$, using central event restrictions. Equivalently use the limit of old local ranks along distinct rational substitutions, by the pencil argument below.

**Rank formula.**
$$
 \boxed{r(P(T))=\int_X\left(\lambda_\infty R_\infty(P,x)
             +\sum_{p,j}\lambda_{p,j}R_{p,j}(P,x)\right)d\mu(x).}  \tag{3}
$$
The same identity holds on every old central event by restricting the integral. In particular the invariant in (1) classifies the ranked diagram in both directions. Kernel tests are finite terms, and conversely equal term ranks give equal distances by taking intersections. Continuity then identifies the completions. A countable generating algebra of old events suffices to read all the densities.

## 2. Old ranks restricted to a new invariant space

Let $H\le V$ be any distinguished unary subspace invariant under $A$. For an old $Y\le V^m$, write $Y|H=Y\cap H^m$. An old map takes restricted domains into restricted codomains by extending it by zero on an old complement and using its entries in $A$. In particular old splittings and isomorphisms remain splittings and isomorphisms on restriction. For every such $H$ one has
$$
              r(Y|H)=\int_X w_H(x)r_x(Y)\,d\mu(x),\qquad
              r(zH)=\int_z w_H\,d\mu .                           \tag{4}
$$
Indeed by [profile comparison](COMPLEMENTS.md#5-passing-to-the-whole-chamber) equal profiles imply an old isomorphism and ordered profiles an injection. For a rational constant profile on a central piece use equal division into isomorphic summands and additivity of the restricted ranks. Finite simple profiles follow by adding pieces. Squeezing $r_x(Y)$ between lower and upper rational step functions proves (4), using profile realization in that same result.

We need a relative version of the [independent coefficient bound](VARIABLE.md#1-independent-coefficient-lists). Suppose $H$ carries a field $L$ of distinguished endomorphisms extending $B$, commuting with restricted old operators and preserving all restricted old labels. Ignore the case $H=0$. For $B$-independent $a_1,\ldots,a_s\in L$ let
$$
          J=\{(a_1v,\ldots,a_sv):v\in H^m\}.
$$
For every old $P\le V^{sm}$,
$$
                       s\,r(P\cap J)\le r(P|H).                  \tag{5}
$$
In fact $P\mapsto r(P|H)$ is modular on old labels, by (4), and continuous since it is additive on nested differences and bounded by old rank there. Thus $r(P|H)-s\,r(P\cap J)$ is continuous and submodular. The [largest minimizer argument](GAP.md#3-the-minimizing-relation-can-be-taken-invariant) makes a minimizer invariant under all old units and hence all old maps. It is a [measurable pasting of $B$-coefficient subspaces](ALGEBRAIC.md#2-a-rank-bound-valid-over-the-whole-chamber).

On a piece $z$ with coefficient subspace $S\le B^{sm}$, the right side of (5) contributes $\dim_B(S)r(zH)$. The equations cutting out the left intersection on the $m$ inputs are a matrix over $L$. Over $zH$ the field acts faithfully if $zH\ne0$, since all its units commute with $z$. If $l$ input coordinates are free after elimination, the intersection has rank $l r(zH)$. Project $S$ onto these $l$ coordinates in every one of the $s$ blocks. No nonzero $B$-linear equation can hold there, since the coordinates vary freely over $zH$ and the $a_i$ are independent. Hence $\dim_B S\ge sl$. Sum over the pieces, proving (5) at the minimizer and therefore everywhere.

## 3. The finite primary calculation

Fix $p$ of degree $d$ and $h\ge1$. Put $H=K_{p,h}$, omitting a zero space. In the ring $B[t]/(p^h)$ lift $t\bmod p$ to a root $e$ of $p$ by Newton correction. This works because $p'$ is invertible modulo $p$ and the error ideal is nilpotent. The difference $s=t-e$ is $p(t)$ times a unit by the divided difference. On $H$ this gives a field $B(e)$, a commuting nilpotent $n=T-e$, and
$$
              \ker(n^i|_H)=K_{p,\min(i,h)}.
$$
The field acts by polynomials in $T$ on $H$, so all its elements commute with restricted old maps and preserve restricted old labels. It acts faithfully since $H\ne0$.

Consider an old pencil $P_0+tP_1$ on an old domain, with old maps as coefficients. We calculate its image rank on the restricted domain $Y|H$. Use the polynomial reduction of [the two-companion proof](RESIDUE-TESTS.md#3-reduction-of-the-pencil) for
$$
                     P_0+(C+sI)P_1\pmod{s^h},
$$
where $C$ is the transposed companion of $p$ on $d$ copies. Its blocks are zeroes and $s^i I$ on $C$-stable old summands $M$, $0\le i<h$. To recall the reduction, choose $C$-stable complements of the kernel and image at $s=0$ by averaging old projections using the polynomial $(p(x)-p(y))/(x-y)$ times $p'(y)^{-1}$ modulo $p(x),p(y)$. Clear the isomorphism block by operations invertible modulo $s^h$, then strip a formal $s$ from the remaining block and recurse. All changes commute with $C$ and remain invertible on restricting to $H$.

Inside $H$ now take the $e$ coordinate $v\mapsto(v,ev,\ldots,e^{d-1}v)$. Its image is the kernel of $C-e$. For each stable old $M$, its preimage in these coordinates has rank $r(M|H)/d$. Indeed (5) gives the upper bound and the stable complementary projection commutes with $C,e$, so the two bounds add to equality. The same argument applies on each $K_{p,i}\subseteq H$, where the same $e$ still acts. Since all coefficient maps commute with $n$, restricting to the $e$ coordinates and evaluating $s=n$ recovers the original pencil on $Y|H$. The rank contribution of $s^i I$ on $M$ is therefore
$$
     \frac{r(M|H)-r(M|K_{p,i})}{d}
       = \int_X\frac{r_x(M)}d(w_{p,h}-w_{p,i})\,d\mu.             \tag{6}
$$

Define finite weights $\lambda^{(h)}_{p,j}$ for $1\le j\le h$ by (1) for $j<h$ and by $h b_{p,h}$ for $j=h$. They sum to $w_{p,h}$ and
$$
            w_{p,h}-w_{p,i}
                 =\sum_{j=1}^h\lambda^{(h)}_{p,j}\max(0,1-i/j).
$$
On the companion test of $p^j$, a block $s^i I$ on $M$ has normalized local contribution $r_x(M)\max(0,1-i/j)/d$, by replacing $s$ by a nilpotent Jordan block of length $j$. Indeed $B[t]/(p^j)\simeq B(e)[s]/(s^j)$ with $t=e+s$, as $p(e+s)$ is $s$ times a unit. Summing (6) proves the finite mixture formula on the restricted domain for **image ranks of pencils**. The endpoint weight $h b_{p,h}$ tends to zero, so the limit contribution is the sum of the asserted weights for this $p$.

We will pass to existentially quantified terms only after adding all pencil contributions. A solution with outputs in $K_{p,h}$ might need witnesses outside that kernel.

## 4. The residual space and assembly

For each irreducible $p$ use the [rank Fitting decomposition](DIVISIBILITY.md#1-a-complete-algebra-of-operators)
$$
   V=K_p\oplus I_p,\qquad
   K_p=\bigvee_j K_{p,j},\qquad I_p=\bigwedge_j\operatorname{im}p(T)^j .
$$
The join and meet are in the complete label lattice. The projection onto $K_p$ along $I_p$ commutes with $A$ and $T$, since both summands are stable under them. For $q\ne p$, Bezout gives $K_{q,j}\subseteq I_p$ for each $j$, hence $K_q\subseteq I_p$. Thus the projections for distinct irreducibles have both products zero. Their sum converges in rank since the image ranks are summable, and its complementary projection has image $G$ of profile $\lambda_\infty$. In particular $G\subseteq I_p$ for every $p$. The polynomial $p(T)$ acts injectively on $G$, hence bijectively by rank-nullity and strictness. If $G\ne0$ this gives a field $B(T)\cong B(t)$ on $G$, preserving restricted old labels setwise.

The generic contribution on $G$ equals the integral of $\lambda_\infty$ times the generic pencil profile. This is immediate for $G=0$. Otherwise apply (5) to the powers $1,T,\ldots,T^{l-1}$ and to one extra power. As in [the coefficient calculation](VARIABLE.md#2-a-coefficient-calculation-without-conjugators), let $L$ be the pencil image rank on $Y|G$ and use the old matrix
$$
       (v_0,\ldots,v_l)\longmapsto
                  (P_0v_i+P_1v_{i+1})_{0\le i<l}
                  \quad\text{on }Y^{l+1}.
$$
Its image and kernel contain the corresponding lists of powers on the image and kernel of the pencil evaluated at $T$ on $Y|G$. Inequality (5) on both gives lower bound $lL$ and upper bound $(l+1)L$ for its image rank after restriction to $G$. By (4) this is the integral of the local old image rank against $\lambda_\infty$. Dividing by $l$, the local ranks tend to the generic pencil rank. Indeed Vandermonde substitution at $l+1$ distinct rationals loses at most one output layer, and along distinct rationals the pencil ranks converge by [interpolation](SPECIALIZATION.md#2-the-interpolation-bound). Bounded convergence proves the assertion.

The restricted domains for finitely many primary kernels of distinct $p$ and for $G$ sum directly inside $Y$, with outputs in the corresponding direct sum. Their domain ranks exhaust $r(Y)$ as the finite lists increase and the exponents tend to infinity, by (4) and (1). Their image rank sum thus tends to the full image rank, since the omitted rank is bounded by the domain deficit. This proves (3) for pencils. Now take the [difference of two pencil ranks](SPECIALIZATION.md#3-every-finite-construction-reduces-to-two-pencils) for a general term. This proves (3) without any assumption that the new predicates have literal infinite meets on vectors.

## 5. Realizing every distribution inside the arithmetic table

Let $\lambda_\infty,\lambda_{p,j}$ be arbitrary nonnegative measurable functions summing to one almost everywhere. Use the [reserved-slot multiplicity construction](FULL-BLOCK-LIFT.md#1-a-simultaneous-supply-of-matrix-units) on two disjoint sets of $N$ spare slots. The all-slot shear $U$ stays unchanged. On the first multiplicity factor of rank $2^N$ take the projections onto initial dyadic fractions of the coordinates. Each fixed dyadic fraction is implemented exactly at all sufficiently late stages. These projections commute with $U$ and preserve old labels by inclusion, as do the matrix units between equal dyadic intervals of that factor. On the second multiplicity factor take unital matrix units of every fixed size by repetition with negligible remainder, again commuting with $U$ and preserving the old labels. These systems commute with the first family. Different sizes on the second factor need not commute.

For the projection $Q_t$ onto an initial dyadic fraction $t$, one has $r(zQ_t V)=t\mu(z)$ for every old event $z$. Indeed the equally sized dyadic pieces are isomorphic on $zV$ by matrix units commuting with $z$. For a dyadic simple function $f$ on the chamber paste these projections on the corresponding old central events to get $Q_f$. For two such functions the rank of $Q_f-Q_g$ is $\int|f-g|\,d\mu$. Thus for any measurable $0\le f\le1$ there is a limit projection $Q_f$ in the full arithmetic graph ring. By continuity
$$
       Q_f Q_g=Q_{\min(f,g)},\qquad r(z Q_f V)=\int_z f\,d\mu .
$$
Each $Q_f$ still commutes with $A,U$ and the second family of matrix units. Here $U$ and the units commute with all old events since they preserve old graph labels.

Enumerate the countable list of types $\infty,(p,j)$. Use the differences of the projections for successive cumulative sums of the $\lambda$ to obtain pairwise orthogonal projections $Q_i$ with profiles $\lambda_i$ and rank sum one. Put $U$ on $Q_\infty V$. On $Q_{p,j}V$ use the companion of $p^j$ in the commuting second family of size $j\deg p$, restricted by $Q_{p,j}$. The sum of these operator blocks converges in rank because the omitted images have rank bounded by the omitted mass. Its graph is arithmetic and the operator preserves all old labels by inclusion.

On every old event, the matrix-unit summands of a block have equal rank. Therefore the companion kernel ranks are the ordinary fractions $\min(1,h/j)$ for $p^h$ on the $(p,j)$ block, and zero for powers of other irreducibles. On the generic block every nonzero polynomial in $U$ acts invertibly by commutation with $Q_\infty$. This gives exactly (2) and hence the prescribed distribution. All uses of infinite sums and assertion of identity of the sum of the projections here are in rank, with strictness at rank zero.

## 6. Actual conjugacy forgets the positive weights

We now restrict to the original arithmetic function space and graphs from its full table. Let $G_D$ be the rational linear bijections fixing each old label on tuples. Equality of distributions gives a ranked diagram isomorphism by (3) and hence actual conjugacy by [the arithmetic matching theorem](CONJUGACY.md#1-lifting-a-whole-table-isomorphism-to-vectors). Thus we may replace each operator by the corresponding explicit block model from Section 5.

**Necessity of support equality.** For each old central event $z$, the algebraic quotient
$$
      zK_{p,j}\big/
         \big(zK_{p,j-1}+p(T)zK_{p,j+1}\big)                     \tag{7}
$$
is zero exactly when $\int_z \lambda_{p,j}\,d\mu=0$. Indeed the rank difference of numerator and denominator is $\int_z(b_{p,j}-b_{p,j+1})\,d\mu$, using the injection in Section 1. Zero rank difference is equality by strictness. The property of being zero is preserved by $G_D$ conjugacy since $B$ and $z$ have old graphs. For the generic type use
$$
             zV\cap\bigcap_{p,j}\operatorname{im}p(T)^j .
$$
Its rank is $\int_z\lambda_\infty\,d\mu$ by the Fitting argument. In the arithmetic function realization these meets are literal intersections. Thus its vanishing too is a conjugacy invariant. Testing all events gives equality of the supports $[\lambda_i>0]$ for every type, modulo null sets.

**Sufficiency.** In the block models the vector space is the unrestricted product of its block spaces $Q_iV$. To see this, the map $v\mapsto(Q_iv)_i$ is injective by literal meets and the vanishing rank of the tail projection. It is onto because the equations $Q_iv=v_i$ are finitely solvable by finite sums, and the original arithmetic realization solves all such families of coset conditions with the finite intersection property. On each old label the same statement holds, adding membership in that label to the equations and using its invariance under all block projections. The operator acts componentwise.

Consider a fixed type $i$ of common nonempty support. On its two block carriers take the distinguished subdiagrams generated by the restricted old labels and the restricted named operator. For any finite term $P$, its two ranks before normalization of the carriers are
$$
               \int_X \lambda_i R_i(P,x)\,d\mu,\qquad
               \int_X \lambda'_i R_i(P,x)\,d\mu.
$$
For finite types this follows directly from the matrix units and (4) on a single matrix-unit summand, which has profile $\lambda_i/(j\deg p)$. For the generic type use the argument for $G$ in Section 4 on that carrier.

At each arity the local term distances are bounded by the arity. The two finite measures $\lambda_i\mu$ and $\lambda'_i\mu$ are mutually absolutely continuous. Thus distances tending to zero in either integral also tend to zero in the other, uniformly over pairs of terms in that arity. For example split the second integral where the density ratio is bounded by a fixed constant and where it exceeds that constant, then make the latter mass arbitrarily small. The term matching consequently extends across both completions to an isomorphism of orders and all rational operations, even though the two ranks need not agree.

The [arithmetic matching argument](CONJUGACY.md#1-lifting-a-whole-table-isomorphism-to-vectors) needs only this order and operation isomorphism. It applies to the block carriers as well. They are arithmetic unary labels. Their subdiagrams have literal meets and the coset property by imposing carrier membership. Every nonzero unary label inside a carrier still has the full continuum family of independent readouts used in that argument, obtained by stage surjections to its representing modules. The cardinal bound is inherited from the original space. We obtain a rational isomorphism of the two carriers preserving the restricted old labels and intertwining the restricted operators. Taking the product of these block maps gives an element of $G_D$ conjugating the original operators. Blocks of zero mass are zero by strictness.

For instance an invisible projection with constant profile $1/4$ and one with constant profile $1/2$ in the construction are conjugate in $G_D$. Both types $(t,1)$ and $(t-1,1)$ are everywhere present. Their named ranked diagrams are distinct.

For a single [chain-ring scalar](CHAIN-LIFT.md) with algebraic residue, write $p$ for its minimal residue polynomial and $\gamma=1-\ell(p(T))$. If $\gamma=1/q$ for an integer $q$, exactly the type $(p,q)$ occurs. If $1/(q+1)<\gamma<1/q$, exactly $(p,q)$ and $(p,q+1)$ occur. This follows from $w_{p,j}=\min(1,j\gamma)$ in (1). Thus every open interval between successive reciprocals yields one conjugacy class for each $p$, and each endpoint gives its own class. The ranked diagram distinguishes every value of $\gamma$.

## 7. Exact approximation by old maps and relations

For a total old map $L$ the rank of agreement with $T$ is
$$
        r(\ker(T-L))=
        \int_X\sum_{p,j}\frac{\lambda_{p,j}}{j\deg p}
                           r_x(\ker p(L)^j)\,d\mu .             \tag{8}
$$
Indeed on a transposed companion the shift rows reduce agreement to the kernel of $p(L)^j$, with its inputs repeated by successive powers of $L$. Transposition here is a similarity over $B$. The generic term contributes zero, by the independent list bound for arbitrarily long lists of powers or by distinct rational specializations.

The exact optimum is
$$
       \boxed{\min_{L\in A}\ell(T-L)=
          1-\int_X\max_p\frac{w_{p,1}(x)}{\deg p}\,d\mu(x).}    \tag{9}
$$
For the upper bound on agreement put $m_p=\sup_j r_x(\ker p(L)^j)$. These numbers sum to at most one almost everywhere, by directness for different $p$. For each $p$ its contribution in (8) is bounded by $m_p w_{p,1}/\deg p$ using (2). Conversely, the maximum is attained pointwise since $\sum_p w_{p,1}\le1$. Choose the first maximizing polynomial in an enumeration measurably. On its event use an old operator annihilated by $p$, obtained by the companion on $\deg p$ [isomorphic summands](DIVISIBILITY.md). Paste these old maps by rank completeness. Formula (8) gives equality. For a single scalar in the chain ring, (9) reduces to $1-\gamma/\deg p$ when the residue has minimal polynomial $p$.

For arbitrary old binary relations the exact minimum subspace distance is
$$
      \min_{P\in D_2}\rho(P,\Gamma_T)
          =\int_X \min\{1,\ 2-2\max_{b\in B} w_{t-b,1}(x)\}
                    \,d\mu(x).                                \tag{10}
$$
Minimize $r(P)-2r(P\cap\Gamma_T)$ by the same invariant minimizer argument as in Section 2, now using $T$ commuting with old operators. The candidate is a measurable pasting of $B$-coefficient subspaces. Zero and full relations both have local distance one. A nonvertical line of slope $b$ has distance $2-2w_{t-b,1}$ and a vertical line distance two. The maximizing choice is measurable as above. This proves (10), including attainment.

The two minima concern the ambient ranked extension in which the graph is measured. As Section 6 illustrates, those numbers need not be preserved by an arbitrary vector conjugacy fixing just the old labels.
