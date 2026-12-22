# Generic shear extensions at arbitrary cardinalities

**Graviterra · Gaussian flags and reconstruction · Written proof**

Use the [module description](MODULES.md), the [classification by multiplicity](EMBEDDINGS.md), and the notion of a generic ranked extension in [the spectral theorem](RESOLVENT.md). Drop the cardinality bound. There is no positive-support assumption on the enlarged diagram.

**Theorem.** For a faithful complete realization $V$ of the seven readings the following conditions are equivalent.

* $V$ admits a generic ranked extension by one operator preserving all old predicates.
* There is $U\in E_D(V)$ with $U-a$ bijective on $V$ for every $a\in A$. Only unary differences are required.
* The density condition below holds.
$$
       \boxed{\qquad
         \operatorname{dens}(zV)^{\aleph_0}=\operatorname{dens}(zV)
                \quad\text{on every homogeneous central piece }z\ne0 .
              \qquad}                                               \tag{1}
$$
Here homogeneous means that all nonzero central subpieces have the same density. It suffices to check (1) on any one countable central partition with homogeneous densities, which exists by the classification. Indeed any other homogeneous piece has positive intersection with at least one element of that partition, forcing equality of their densities. One should not demand (1) on inhomogeneous pieces. Their densities may be countable suprema of the homogeneous densities, and exponentiation by $\aleph_0$ need not preserve such suprema.

This is an existence theorem. The action witnessing the second condition need not be the graph chosen in the first. The first condition implies the second by the specialization test on $tI-a$. Its leading coefficient is the identity, so its rank tends to one along distinct rational parameters. The generic extension realizes this rank, hence the map is bijective by strict rank and rank-nullity. We prove the remaining implications.

## 1. A polynomial obstruction to low density

Assume the second condition and restrict to a homogeneous central piece, writing its identity as $1$, renormalizing ranks to mass one, and denoting its density by $\kappa$. Every nonzero central subpiece has the same density. The old operator algebra is $A$ on this piece. The condition persists on the piece by extending an old map by zero elsewhere and using commutation with the central projection. The [unary difference argument](FINITE-ORBITS.md) proves $\kappa\ge\mathfrak c$ and proves that monic polynomials in $U$ with coefficients in the center of $eAe$ are bijective on $eV$ for every nonzero idempotent $e$.

Suppose $\kappa$ is uncountable. By the homogeneous classification $V\simeq\widehat{A^{(\kappa)}}$. Then for every nonzero polynomial $P\in A[t]$ with central variable $t$,
$$
                      \operatorname{dens}\big(P(U)V\big)=\kappa.
 \tag{2}
$$
The polynomials violating this would form a nonzero two-sided ideal, including the zero polynomial. The operators $P(U)$ are continuous for the old metric, so products cannot increase the density of the intermediate image, and a finite sum of cardinals less than $\kappa$ stays below $\kappa$. Choose an offending nonzero polynomial of least degree. By multiplying its leading coefficient by an inner inverse, and compressing the resulting polynomial to the corner of the new leading idempotent $e\ne0$, obtain a monic polynomial $Q\in(eAe)[t]$ of the same degree still in the ideal. Commuting $Q$ with any constant in $eAe$ lowers the degree. Hence its coefficients are central in this corner. Now $Q(U)$ on $eV$ is $eAe$-linear and injective, hence isometric. Indeed the metric from $eAe$ on $eV$ equals the old one, using unnormalized rank, because a supporting $a\in A$ can be replaced by $eae$ without increasing rank. But $eV$ has density $\kappa$ by taking the vector $e$ in each free coordinate. This contradicts membership in the ideal and proves (2).

## 2. Multiple iterates in fresh coordinates

Keep the uncountable homogeneous case. For a vector $x$ write
$$
                   s_d(x)=r(\sigma_D(x,Ux,\ldots,U^{d-1}x)).
$$
Fix an idempotent $p$ of rank $1/d$ and a set $J$ of fewer than $\kappa$ free coordinates. We claim there is a vector $x\in pV$ with all $d$ iterates zero on $J$ and $s_d(x)>1/2$.

First, for any nonzero row $(b_0,\ldots,b_{d-1})$ with $b_i=b_i p$ there is a vector $y\in pV$ with these zero-coordinate restrictions for which $\sum b_i U^i y\ne0$. Indeed on $V$ impose the finitely many equations
$$
                \pi_J U^i p v=0,\qquad 0\le i<d,
$$
where $\pi_J$ projects to the indicated free coordinates. These are $A$-linear maps, and their common kernel has a closed complement of density less than $\kappa$. To see this, the combined map is isometric on a closed complement and its target has density at most $\max(\aleph_0,|J|)<\kappa$. If the polynomial vanished on the kernel its whole image would have density less than $\kappa$ by continuity, contradicting (2). Take $y=pv$ for the resulting vector $v$.

Choose successive such vectors $y_n$, avoiding both $J$ and all coordinates used by the previous lists of iterates. Each list uses only countably many coordinates by the tail formula. At each step maximize, up to half the supremum, the increase in the rank of the join of the supports of the lists. This supremum is positive unless that join is already $(\operatorname{im}p)^d$. Indeed a nonzero row of a projection off the join inside this product, extended by zero on the complementary kernel of $\operatorname{diag}(p,\dots,p)$, gives the preceding polynomial test. The total join is the full product. Otherwise the same row test on the final join, avoiding the union of all used coordinates, would still give a positive increase available at every step. This contradicts summability of the increases.

Finally the support of a sum of finitely many lists using disjoint free coordinates is exactly the join of the individual supports. One inclusion follows by addition and the other by the $A$-linear coordinate projections, which preserve old labels. A finite partial sum $x$ therefore answers the claim.

## 3. A single resolvent separates arbitrary sequences

Take compatible nested dyadic matrix units with diagonal projections indexed by residues modulo $2^n$, each refined by its two lifts. Their construction is given in [the matrix completion argument](MODULES.md#6-universal-actions-by-the-matrix-rank-completion). Put $p_n$ equal to the projection at residue zero. Let $a$ be the rank limit of cyclic shifts by one. The shifts and inverse shifts are Cauchy, since doubling a cycle instead of repeating it changes only two arrows. Thus $a$ is a unit. For each $n$ with $d=2^n$ the projections
$$
                    q_i=a^i p_n a^{-i},\qquad 0\le i<d
$$
are orthogonal and sum to one, and $a^d$ commutes with $p_n$. This follows at every finer finite level, hence in the limit. Also $p_{n+1}\le p_n$.

For any $x\in p_nV$ put $y=(U-a)^{-1}x$ and $w=p_n y$. Since $U$ commutes with $A$ and is invertible, projecting $Uy-ay=x$ onto the successive tower levels gives
$$
                 q_i y=a^i U^{-i}w,\qquad
                  U^{d-1}x=(U^d-a^d)w .
$$
Consequently
$$
                 s_d(x)\le s_{2d}(w)\le 2s_d(w)=2|y|.              \tag{3}
$$
For the first inequality, shifting a tuple by $U^{d-1}$ leaves its old support unchanged, since $U$ and its inverse preserve all old labels. The shifted list is an old matrix image of the first $2d$ iterates of $w$. The next inequality is subadditivity on the two lists. For the equality, the tuple $(q_i y)_i$ is an old matrix image of $y$ with old inverse given by summing, and multiplying by $a^{-i}$ on each coordinate recovers the list of backward iterates of $w$. Reversal and a common shift give the forward list. These transformations preserve the support ranks in question.


For each pair $(n,\alpha)\in\mathbb N_{>0}\times\kappa$ choose $x_{n,\alpha}\in p_n V$ by Section 2, with $s_{2^n}(x_{n,\alpha})>1/2$. Choose the coordinate sets of the corresponding lists of iterates pairwise disjoint across **all** pairs. This is possible by recursion on the initial ordinal of $\kappa$. At each earlier step only countably many coordinates were used, and fewer than $\kappa$ steps have passed.

For every sequence $\xi\in\kappa^{\mathbb N_{>0}}$ form
$$
          x_\xi=\sum_{n\ge1}x_{n,\xi(n)},\qquad
          y_\xi=(U-a)^{-1}x_\xi.
$$
The series converges in the old metric by $|x_{n,\xi(n)}|\le2^{-n}$. For $\xi\ne\eta$ take the first differing index $n$ and $d=2^n$. The difference $x=x_\xi-x_\eta$ belongs to $p_n V$ by nesting and closedness. The list of its first $d$ iterates projects on the coordinates used by $(n,\xi(n))$ to the full list for $x_{n,\xi(n)}$. The earlier terms cancel and every later list was chosen disjointly for at least this many iterates. All these projections and iterates are continuous, so this holds on the infinite sum. Thus $s_d(x)>1/2$, and (3) gives
$$
                              |y_\xi-y_\eta|>1/4.
$$
This separated family forces $\kappa^{\aleph_0}\le\kappa$. We have never applied continuity of the resolvent in the old metric.

This completes necessity of (1).

## 4. Realizations of every permitted homogeneous density

Take any infinite cardinal $\kappa$ with $\kappa^{\aleph_0}=\kappa$ and an index set $I$ of that size. Use the same finite modules $M_n$, lengths $L_n=\log_2|M_n|$ and free ultrafilter as the [arithmetic function realization](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REALIZATION.md). Replace the domain at each stage by $M_n^I$ and allow functions to $M_n$ depending on **finitely many** coordinates, with this finite list allowed to vary with $n$. Quotient by the functions of vanishing normalized log image size in the ultralimit. Use the same hat interpretation by counting attained cosets modulo the stage submodules.

For clarity, this keeps the full ranked diagram of arithmetic labels. Sums and finite tuples of the allowed functions still depend on finitely many coordinates. Choosing pointwise representatives of cosets, solving for inverse images and splitting sums use only functions of the attained values, so do not increase the number of input coordinates. The same applies to dividing by a nonzero integer up to negligible image size. Every finite-arity test of proper inclusion is witnessed by a function enumerating the stage submodule on a fixed finite list of distinct coordinates, at least as many as the arity. Thus the original proof of the four operations, rationality and separation applies. The literal intersection argument uses only the same coset count. The proof of [coset compactness](COMPLETE.md#2-the-two-examples-satisfy-coset-compactness) also applies because the chosen diagonal solution at each stage is one permitted finite-coordinate function. It yields completeness in the old vector metric. A nonzero vector has positive log image size, which is a lower bound for the ranks of all labels containing it, also in any subdiagram.

There are at most $\kappa$ choices of a finite-coordinate function at each stage and at most $\kappa^{\aleph_0}=\kappa$ elements of the resulting space. On the other hand the coordinate readouts $x_i$, $i\in I$, have pairwise differences with full old support. At every stage each difference takes all values in $M_n$, so its attained coset cost modulo a label $P$ is exactly $1-r(P)$ in the limit. Restricting to any nonzero old central $z$ gives pairwise distances $\ell(z)$ between the $z x_i$ by the support image identity. Hence every nonzero central restriction has density $\kappa$.

The original generic shear graph survives with the same ranks, since all labels and operations of the arithmetic table are realized faithfully. For a fixed old central piece, restrict to it the diagram generated by the old predicates and this graph. All those labels split over the piece because the shear commutes with the old central projection. The positive-support condition persists. Thus by the homogeneous classification a generic extension can be transported onto any homogeneous part of the requested density.

Finally paste the countably many homogeneous pieces by the old central product decomposition. On each piece use the restriction of the same original expanded diagram just described, with ranks renormalized on that piece. Every old label and the new graph have exactly their old or original expanded ranks by summing the ranks of their pieces. Every finite term is computed pointwise, with witnesses pasted in the product. The extended labels can be completed by taking the corresponding original expanded labels, which continue to split by continuity. Positive support follows by taking any nonzero component and multiplying its strictly positive lower bound by the positive mass of that piece. This proves sufficiency in (1).

## 5. Why both the cardinal arithmetic and the central restriction matter

Take $\kappa_0=\mathfrak c$ and $\kappa_{j+1}=2^{\kappa_j}$. Each $\kappa_j$ is fixed by exponentiation by $\aleph_0$, but their supremum $\lambda$ is not. Indeed, partition an index set of size $\lambda$ into sets $J_j$ of sizes $\kappa_j$. Given a list $(s_\alpha)_{\alpha<\lambda}$ of sequences in $\lambda$, choose the $j$th entry of a new sequence outside $\{s_\alpha(j):\alpha\in J_j\}$. It is missing from the list, proving $\lambda^{\aleph_0}>\lambda$.

* The homogeneous module $\widehat{A^{(\lambda)}}$ admits every characteristic-zero field of size at most $\lambda$, including $\mathbb Q_2$, by [the field criterion](EMBEDDINGS.md). It admits no generic ranked shear by (1).
* Split the chamber into countably many positive central events $z_j$. On $z_j$ take the completed free module over $z_jA$ of multiplicity $\kappa_j$ and paste them by the central product. Its total density is also $\lambda$ by finite truncation and the projections to each piece. It does admit a generic ranked shear, since (1) holds on every homogeneous part.

Thus total density alone cannot replace the local test. Even a very large field of invisible operators can exist without the mixed ranked extension in these larger cardinalities.

**Smaller list of tests.** By [Section 4 of the unary argument](FINITE-ORBITS.md#4-only-the-shift-needs-surjectivity), one may weaken the second condition of the theorem to injectivity of each $U-a$, $a\in A$, together with surjectivity of $U-S$ for the single fixed dyadic shift $S$. Choose that shift globally before taking central restrictions. Its matrix units and ranks have the required properties on every restriction because the diagonal summands are equivalent and sum to the identity. No choice depending on $U$ is needed.
