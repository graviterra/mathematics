# Local lattices and the product inequality for the two-bit flags

**Restricted theorem.** On the two fair bits of [the flag construction](TWO_BITS.md), keep all paths on their subsets, all permutations of the four outcomes and all replication data internal to those coordinates. The construction satisfies (A1)–(A6) and the Frobenius condition of [Definitions 5.1–5.3](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=12) with this restriction. In particular all primes, all finite matrix arities and all real weights are included. This is a written proof. The restriction excludes replication of a whole pair into two fresh pairs.

## Global space and measurable local spaces

Use the rational space and the metric closure from the flag construction. That note verifies (A1)–(A3). Write $b$ for the Gaussian base point. The global mass is one since we divide every fibre dimension by two.

At a prime $l$ add an independent uniform $u\in[0,1)$. Use the additive group of measurable sections of $\mathbb Q_l^2$ modulo almost-everywhere equality. In arity $r$ use all measurable fields of closed $\mathbb Z_l$-submodules of $\mathbb Q_l^{2r}$, identified with their full section modules. Set
$$
 \operatorname{rel}(A,B)=\tfrac12\mathbb E\log_l[A:A\cap B]
$$
with infinite index assigned infinity.

A closed submodule is a vector space plus a compact module. If it is unbounded, normalize a sequence going to infinity by multiplying by increasing powers of $l$ to reach the unit sphere. A subsequence converges to a unit vector $v$. For every integer $k\ge 0$, $l^{-k}v$ belongs to the closed module by taking the same limit after shifting exponents. Split off the resulting line and induct on ambient dimension. A bounded closed module is compact. This description proves that linear images and sums are closed, by taking the quotient by the vector part. Intersections and inverse images are closed directly.

Measurability can be tested by hits on compact open balls from a countable basis. For a finite system of module memberships and linear equalities, restrict unknowns to a compact ball and check feasibility to increasing precision. At each precision finitely many residue cells suffice. A hit for each membership and satisfaction of the linear conditions modulo the precision are measurable tests. Compactness and closedness give an exact solution if all precisions succeed. Exhaust by balls to allow unbounded unknowns. The same tests select solutions measurably by choosing the first feasible ball and then nested feasible cells. This proves the operations on section modules are the actual fibre operations. It also detects index at least $k$ by asking for $k$ elements in distinct cosets, since nonmembership in a closed subgroup is witnessed by a disjoint open cell. In particular inclusions can be checked almost everywhere.

(D1)–(D4) follow by the index chain rule and the first isomorphism theorem. For (D5), either monotone chain with bounded expected relative length has a finite limiting integer length almost everywhere by monotone convergence. It stabilizes there. The eventual field is measurable as an almost surely eventual value and has the required convergence by integration of the remaining length.

## Getting real scales at a discrete prime

Use the standard module $o=\mathbb Z_l^2$ and set
$$
  (\pi^t A)(b,u)=l^{\lfloor u+t\rfloor} A(b,\{u+t\}),\qquad
  \sigma_s=\pi^{-s}.
$$
The carry in addition gives the group law. This is an order automorphism on the full structure, preserves relative dimension by change of variable and commutes with all matrix operations. Use the integral action on the three lines from the flag construction everywhere. This gives the required group action and preserves $o$.

Take Cl to consist of compact fibres with $\operatorname{rel}(S,o^r)<\infty$ and $\pi^t S\subseteq S$ for each fixed $t\ge0$ as an inclusion of section modules. Take Lat to require also $\operatorname{rel}(o^r,S)<\infty$. Thus a lattice admits bounds
$$
  l^b o^r\subseteq A\subseteq l^{-a}o^r
$$
for integrable nonnegative integer functions $a,b$ (locally reusing the letter $b$). The two index lengths themselves suffice. Such bounds imply finite relative dimensions by multiplying by the fibre dimension.

* (T1)–(T2) follow by the bounds. An integral matrix maps the standard lattice into the standard lattice. For a split surjection and its section, the integral right inverse provides the inner bound on the image, and the left inverse provides the outer bound on the preimage. Intersections with lattices, sums with lattices and direct sums use maxima of the bounds. All the operations preserve the required inclusions.
* (T3) follows since convergence in both relative lengths gives a subsequence of eventual fibre equality almost surely. The bounds on the two expected lengths for the limit follow by the triangle inequality for index lengths. For each fixed $t$, invariance of relative length and the triangle inequality preserve the inclusion.
* (T4) follows from the action and $\int_0^1\lfloor u-s\rfloor\,du=-s$. There are $2r$ coordinates and a factor $1/2$.
* (T5)–(T7) follow from compactness, the outer bound, the group law and the defining inclusion. Adding a shifted standard lattice supplies the inner bound. The shift carries integrable bounds to integrable bounds.
* (T8) holds since $S_1+l^n o^r$ decreases to $S_1$ and any finite collection of distinct cosets represented by elements of $S$ is eventually distinguished. Use monotone convergence.
* (T9) uses $S_\infty=\bigcap_n A_n$. The given recursion implies $A_n=A_m+l^n o^r$ for every $m>n$. Each required coset meets the nested compact fibres and hence their intersection. Nested compactness also makes intersection measurable by testing each compact open ball. The outer bound comes from $A_0$. Inclusions are preserved by countable intersection.
* (T10) follows by eventual containment in each fibre and domination by the two index lengths at zero. For nonzero integers multiplication acts by the valuation shift, because units preserve every fibre.

## Specialization and continuous lattice map

Specialize $U$ to $(U\otimes\mathbb Q_l)\cap o^r$ independently of $u$. This is pure by scalar multiplication and intersection, and has rank equal to the global dimension by saturation and reduction modulo $l$. Extension of scalars and intersection give the required monotonicity, direct sums, inverse-image intersections and containment for images. The group preserves the integral lattice.

For a global filtration $y$, use its measurable fibre flags as in the flag construction. Let $\lambda y$ in each fibre be the sum over its at most two jump values $a$ of
$$
 l^{\lfloor u-a\rfloor}\operatorname{sp}(y^a).
$$
Here the jumps and steps are read in the individual fibre. Use a saturated integral basis adapted to the single flag. Such a basis exists by successive splitting of primitive inclusions. The formula gives one exponent per vector. It has both integrable bounds by the second moment condition, and $\pi^t\lambda y\subseteq\lambda y$ for $t\ge0$ by the carry identity. For a finite-valued flag, all summands come from its finite global jump list and every intermediate term is contained in a jump term. This proves the least-upper-bound assertion even in the whole distinguished local structure.

Averaging the two exponents gives $\operatorname{ind}(\lambda y)=\tfrac12\mathbb E\sum_i a_i$. For a pair $y,z$ choose a simultaneous **rational** splitting with weights $a_i,b_i$. At shift $r\ge0$ the fibre flag $c^a=y^a\cap z^{a-r}$ has weights $\min(a_i,b_i+r)$. Its lattice is in both $\lambda y$ and $\sigma_r\lambda z$ by monotonicity of each summand. Thus
$$
 \operatorname{rel}^{\circ}(\lambda y,\sigma_r\lambda z)
 \le \tfrac12\mathbb E\sum_i (a_i-b_i-r)_+.
$$
Indeed the index of the common lattice is half the expected sum of the two minima, and shifting the second filtration adds the shift to each of its scores by the carry identity. Only each individual index needs an integral basis. The pair need not split integrally. Integrating and adding the reversed comparison gives $d_X^2\le d^2$. Comparing with the zero flag gives membership in $X$ and proves (A4).

## Product inequality (A5)

Fix an instance of the axiom. Work first at one Gaussian point. In row $j$ the initial space $U_j$ is zero, full or one of the three primitive lines. Quotient it out by an integral surjection with $r_j=2-\dim_{\mathbb Q}U_j$ rows. Use the identity, no rows, or a single row $(1,0),(0,1),(1,-1)$ as appropriate. These maps have integral sections. Saturations of spaces containing the kernel therefore pass to saturations in the quotient.

Read columns $v_i$ in order. Their two candidates in the quotient are the projected columns of $v_i\otimes I_2$. Choose $k_i$ of them, greedily adding each new independent vector modulo the earlier span. The chosen columns give a square matrix of nonzero integral determinant $D$ because the final space is full. Use determinant one for the empty matrix. The integers $k_i$ are the fibre dimension increments.

At prime $l$, at stage $i$ the full image together with the previous saturated span contains the chosen new columns together with that saturated span. Its index in the new saturation is consequently at most the corresponding index using only those chosen columns. The latter indices multiply to $l^{v_l(D)}$. Indeed, the submodule generated by the new columns meets the preceding rational span trivially, so replacing the preceding saturation by its chosen sublattice multiplies the index by exactly the preceding accumulated index. The original weighted local costs summed over all primes in this fibre are thus bounded by $\frac12\log |D|$.

Bound $|D|$ by the permanent of the absolute matrix. Give each nonzero permutation term probability proportional to its absolute product. Then log permanent is the expected sum of log absolute entries plus the entropy of this permutation, at most the sum of the separate row entropies plus the same expected log contribution. Write $p_{jai}$ for the probability that quotient row $a$ of block $j$ uses either chosen column from block $i$, and put
$$
 w_{ji}=\tfrac12\sum_{a=1}^{r_j}p_{jai}.
$$
These weights vanish off the allowed support and have marginals $r_j/2,k_i/2$. All nonzero entries used in block $(j,i)$ have magnitude $|v_{ji}|$. For $r_j=2$ each row has at most one possible internal column for each $i$, so half the sum of the two row entropies is bounded by the entropy of their average. For $r_j=1$ there are at most two possible internal columns for each $i$, giving half entropy at most
$$
 \tfrac12(H(p)+\log 2)=\sum_i\eta(p_i/2)
$$
where $\eta(t)=-t\log t$ with $\eta(0)=0$. Empty rows cost zero. We conclude
$$
 \tfrac12\log|D|\le\sum_{j,i}\bigl(w_{ji}\log|v_{ji}|+\eta(w_{ji})\bigr)
$$
with zero contributions where the weight vanishes. Average the weights over the base. There are finitely many possible quotient patterns, the prime sums are nonnegative, and concavity of $\eta$ gives the same bound at the averaged weights with exactly the prescribed marginals. The extra terms $\eta(\dim U_j)$ in the axiom are nonnegative. This proves (A5).

## Reduction and Frobenius

At $p$ reduce each saturated specialization modulo $p$ in the standard lattice and extend to $\overline{\mathbb F}_p$. Take all measurable fields in the residue object. This preserves dimensions, order, direct sums and the action. The three lines stay distinct and give exactly the flags of the residue object, which satisfies the object axioms by the same construction. For an integral matrix the image of the reduction is contained in the reduction of the image. The missing fibre rank counts positive valuations among the nonzero elementary divisors of the map on the saturated source. Their sum is the local index length in the saturation of the image and bounds that count. Integrating proves (A6). Finally every reduced space has a basis over the prime field. Frobenius applied entrywise preserves the rank of the image of that basis under any matrix over the algebraic closure, by the minor test. This gives Definition 5.3 for this restricted universe.

## A sufficient product test in arbitrary rank

The same argument gives a useful higher-dimensional version of (A5). In a measurable rational fibre of rank $d$ normalize by $1/d$ and keep the specialization by saturation in one fixed integral frame. Assume every allowed initial step has an integral basis for its saturated lattice with all maximal minors in $\{0,1,-1\}$ in that frame. The basis may vary with the step. Call the matrix of these columns $A_j$ in row block $j$.

Begin with the internal columns $A_j$ supported in their separate row blocks and append the independent columns selected from each $v_i\otimes I_d$ in order. As before the absolute determinant bounds all prime costs by the index chain, since the internal columns already generate the saturated initial module. Expand by the row sets allocated to each $A_j$. Each such maximal minor has absolute value at most one. For each remaining physical row, the column block $i$ determines at most one available scalar column, since the matrix uses $I_d$. Thus each surviving term after grouping the internal determinants is specified by labelling each physical row as internal or by $i$. Its absolute size is at most the product of the corresponding $|v_{ji}|$ over noninternal rows.

Apply the same probability and entropy argument to these labels and average the $d$ row distributions in each block. The internal marginal equals $\dim U_j/d$ in the fibre, and the other marginals give $w_{ji}$. Concavity bounds the normalized entropy by $\eta(\dim U_j/d)+\sum_i\eta(w_{ji})$. Integration gives (A5) including its internal entropy term. The minor hypothesis leaves finitely many possible rational planes in each fixed dimension, since the maximal minors determine the plane. This criterion alone imposes no Gaussian law or replication property.
