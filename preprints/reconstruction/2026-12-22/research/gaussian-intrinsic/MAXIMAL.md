# How large a realization needs to be to carry the shear's full rank law

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $D$ be the completed seven-reading diagram, $A$ the algebra of its distinguished operators and $\mathfrak c=2^{\aleph_0}$. A vector realization is called complete here if it has literal intersections of labels and is complete for the least-support metric. We work on rational vector spaces of cardinality at most $\mathfrak c$. All isomorphisms below respect every old label. Implementing maps for finite relabelings are allowed, without requiring an isomorphism to intertwine independently chosen implementations.

A **generic ranked extension** on the same vector space adds a distinguished graph $G_U$ in a larger ranked diagram. The operator preserves all old labels on tuples. Every finite construction using old labels and this graph has the limiting rank obtained by replacing $U$ with distinct rational scalars, as in [the specialization theorem](SPECIALIZATION.md). Require that each nonzero vector in the larger diagram has positive infimum of the ranks of labels containing it. Literal intersections and complete label sorts suffice for this last condition. We do not require completeness of vectors for the new metric.

**Theorem.** For a faithful complete realization $V$ the following are equivalent.

1. It admits a generic ranked extension as above.
2. It admits the original joint ranked extension, including the arithmetic scalar field, the shear and its cubing conjugator, with the original positive-support property.
3. As a left $A$-module it is isomorphic to
   $$
                          \widehat{A^{(\mathfrak c)}} .             \tag{1}
   $$
   The completion is for the rank of a row of elements, as in [the module theorem](MODULES.md#3-cyclic-coordinates-and-arbitrary-prescribed-independent-families).
4. It is isomorphic on **all completed labels** to the original function realization.

In particular a **single** generic graph already forces the largest possible multiplicity on every positive central part. Condition 2 may use the entire original table of stage submodules. It asks for existence of some such extension on $V$, without prescribing the image of an operator chosen in condition 1.

The regular realization $V=A$ has the same completed diagram, the same rational dimension and the same bare cuts up to rational isomorphism. It fails condition 1 even if the new support condition is dropped. For any candidate $U$ on this space, the nonzero vector $1$ satisfies $U(1)=a\cdot 1$ for the old operator $a=U(1)\in A$. But the generic law gives $\ker(U-a)=0$ for every old $a$, by the pencil bound on $tI-a$. This contradiction does not require any continuity of $U$.

## 1. A vector with independent iterates

Assume condition 1. By the [complement theorem](COMPLEMENTS.md) and the [module theorem](MODULES.md), the operator $U$ commutes with the left $A$-action. Every $U-a$, $a\in A$, is bijective. Indeed the image rank of $qI-a$ tends to one along distinct rationals by [interpolation](SPECIALIZATION.md#2-the-interpolation-bound), using the leading coefficient $I$. Thus the image rank at $U$ is one, giving surjectivity and zero kernel by strictness and rank-nullity.

Take a nonzero vector $x$ and let $\delta>0$ bound below the ranks of all new unary labels containing it. Write
$$
 R_n=\sigma_D(x,Ux,\ldots,U^{n-1}x),\qquad s_n=r(R_n),\qquad s_0=0 .
$$
For any scalar parameter $T$ put
$$
           Y_n(T)=\{y:(y,Ty,\ldots,T^{n-1}y)\in R_n\}.
$$
At $T=U$ this is a new label containing $x$. For $n$ distinct rational parameters $q_j$ the corresponding lists drawn from $Y_n(q_j)$ sum directly inside $R_n$ by Vandermonde. Taking the parameters along distinct rationals and using generic ranks gives
$$
                        n\delta\le n\,r(Y_n(U))\le s_n .           \tag{2}
$$

Let $P_n$ be the last-coordinate subspace of $R_{n+1}$ when its first $n$ coordinates are set to zero. Its rank is $s_{n+1}-s_n$, since projecting a support gives the support of the projected tuple. With $A$ acting on the left, one has
$$
             b U^n x\in \sum_{i<n} A U^i x
                   \quad\Longleftrightarrow\quad bP_n=0.          \tag{3}
$$
Indeed an equation with old operator coefficients holding on the tuple holds on its entire old support. Conversely if $b$ kills $P_n$, the last-coordinate readout by $b$ is a well-defined distinguished linear function of the first $n$ slots on $R_n$. Extend it by zero on a distinguished complement. Its entries lie in $A$. The case $n=0$ is the ordinary annihilator test.

The left ideals in (3) increase with $n$ by applying $U$ and using commutation. Hence $P_{n+1}\subseteq P_n$, since each $P_n$ is the kernel of an old projection. By (2) their limiting rank is at least $\delta$. Take a projection $p$ onto their meet and set $w=px$. Then
$$
              \sum_{i=0}^m b_i U^i w=0,\quad b_i\in Ap
                        \quad\Longrightarrow\quad b_i=0\ \text{for all }i .
                                                                     \tag{4}
$$
Indeed the highest coefficient kills $P_m$ by (3), hence kills the image of $p$, and equals $b_m p$. Descend through the list. If $x$ was in a central summand $zV$, all iterates are there and $p=zp=pz$.

## 2. Continuum many operators with independent moment sequences

We need elements $a_\theta\in pAp$ indexed by $0<\theta<1$ such that, for any finite list of distinct parameters,
$$
       b_j\in Ap,\quad \sum_j b_j a_{\theta_j}^{\,n}=0
              \text{ for all }n\ge0
              \quad\Longrightarrow\quad b_j=0\ \text{for each }j .  \tag{5}
$$
The zeroth power in this corner is $p$. The coefficients $b_j$ need not commute with the $a_\theta$.

Use the nested binary matrix units of [the division theorem](DIVISIBILITY.md#6-two-consequences-for-scalar-questions) inside the corner, with ranks normalized by $r(p)$. At level $m$ index the $2^m$ diagonal projections by residues modulo $2^m$, refining each residue by its two lifts. Compatible diagonal projections describe the measurable events of independent fair bits $\omega=(\omega_0,\omega_1,\ldots)$ in the rank completion. A finite union of cylinders has rank its probability, and approximation in probability gives all events. Let $S$ be the rank limit of the cyclic shifts by one. It is a unit, since the inverse shifts also converge. Conjugation by $S$ implements addition by one with carries on this bit space, first on cylinders and then on all diagonal events. Denote this transformation by $T$.

Set
$$
        z(\omega)=\sum_{i\ge0} \omega_i 2^{-i-1},\qquad
        d_\theta(\omega)=2^{\mathbf1_{\{z(\omega)<\theta\}}},
            \qquad a_\theta=d_\theta S .
$$
Here a two-valued function means the indicated rational combination of the two projections. In the corner
$$
            a_\theta^n S^{-n}=
                  \prod_{i=0}^{n-1} d_\theta\circ T^{-i}
                           =:D_{\theta,n}.                        \tag{6}
$$
For each bit sequence the number of visits to the indicated event in $n$ steps, divided by $n$, tends to $\theta$. Indeed every block of $2^m$ steps visits each of the first-$m$ bit patterns once. Approximate the initial interval from above and below by unions of these patterns, allowing endpoint patterns on both sides. The estimate is uniform in the starting point. Thus
$$
             \frac{\log_2 D_{\theta,n}(\omega)}{n}\to\theta .
$$
The positive integer sequences in (6) for distinct parameters are linearly independent over $\mathbb Q$ at every point: divide a proposed nontrivial relation by the sequence of greatest growth among its nonzero terms and take the limit.

Multiply the equations in (5) on the right by $S^{-n}$. On a measurable partition of full mass some finite square minor of the matrix $(D_{\theta_j,n})_{n,j}$ is invertible, with its entries fixed rationals on that piece. Use the first successful list of rows and refine by their finitely many values. This partition is countable. Multiply each equation on the right by the projection of the piece and invert the ordinary rational matrix. Each $b_j$ kills every such projection. Their finite sums converge in rank to $p$, proving (5).

## 3. Resolvents turn those moments into independent vectors

Define
$$
                     v_\theta=(U-a_\theta)^{-1}w.
$$
These vectors belong to $pV$, since $p$ commutes with $U-a_\theta$ and fixes $w$. We claim they give an injection of the algebraic direct sum of $\mathfrak c$ copies of $Ap$ by the rule $b\mapsto b v_\theta$ on each copy.

Suppose $\sum_{j=1}^s b_j v_{\theta_j}=0$ with $b_j\in Ap$ and the parameters distinct. Write $a_j=a_{\theta_j}$ and $c_i=\sum_j b_j a_j^i$. Iteration of $U v_{\theta_j}=a_j v_{\theta_j}+w$ gives for every $n\ge1$
$$
          \sum_{i=0}^{n-1} c_i U^{n-1-i} w
                         =-\sum_j b_j a_j^n v_{\theta_j}.          \tag{7}
$$
If $c_k$ is the first nonzero coefficient, take $n=k+1,\ldots,k+m$. The right-hand list has old support rank at most $s$ because it is the image of $s$ vectors by an old matrix.

The left-hand list has old support rank at least $m\,r(c_k)$. In fact the old support of $(w,Uw,\ldots,U^{m-1}w)$ is the full product of $m$ copies of $\operatorname{im}p$. If it were smaller, a row of a projection off that support, restricted to the product, would give a nonzero equation forbidden by (4). An old matrix takes support to support by the image and inverse image tests. The left-hand list is the image by a triangular matrix with diagonal $c_k$ on those copies, giving the stated bound by successive projections. Since $c_k=c_kp$, restriction to the corner costs nothing. Taking arbitrarily large $m$ contradicts (7). All $c_i$ vanish, so (5) proves the claim.

This is the reason for requiring the generic rank law. An abstract field action can have $U-a$ singular for an old $a$, even when every nonzero rational polynomial in $U$ is invertible.

## 4. Recovering the entire module

On any nonzero central event $z$ choose a nonzero $x\in zV$ by faithfulness. Sections 1–3 give $\mathfrak c$ independent copies of $Ap$ supported there, for a nonzero $p\le z$. On some positive subevent $e\le z$ the local rank of $p$ is at least $1/d$ for a fixed positive integer $d$. Restrict the copies to $Aep$. A direct sum of $d$ such modules contains a copy of $Ae$. Indeed by the [profile comparison](COMPLEMENTS.md#5-passing-to-the-whole-chamber) the distinguished image of $e$ is a summand of $d$ copies of the image of $ep$. Precomposition with the split surjection onto the former embeds $Ae$ into $(Aep)^d$. Grouping disjoint lists of length $d$ therefore gives $\mathfrak c$ independent copies of $Ae$.

Choose a maximal disjoint family of such events $e_j$. It is countable by positivity of their measures and covers almost everywhere by the preceding argument. Index the copies on every event by the same continuum of indices. For each index sum the corresponding cyclic generators over all $j$. These sums converge by completeness since tails are supported on the remaining events. Each resulting generator gives a free copy of $A$, and all these copies are independent, as checked on each event separately. The projections of the events sum in rank to one.

By [the cyclic decomposition and absorption argument](MODULES.md#3-cyclic-coordinates-and-arbitrary-prescribed-independent-families), a complete module of cardinality at most continuum with these independent free copies is isomorphic to (1). This proves $1\Rightarrow3$.

The original function realization is complete with literal intersections, also in the full arithmetic table, by [the support and coset argument](COMPLETE.md#2-the-two-examples-satisfy-coset-compactness). The original shear satisfies the generic law by [specialization](SPECIALIZATION.md). Applying the result just proved to that realization identifies it too with (1). Hence $3\Rightarrow4$. Transporting the original expansion gives $4\Rightarrow2$, and $2\Rightarrow1$ is immediate.

The same proof of $1\Rightarrow3$ only needs the old realization to be complete, positive new support in every nonzero central part for at least one vector there, bijectivity of every $U-a$, and the rank bounds in (2). It does not require that the old and new least-support metrics agree.
