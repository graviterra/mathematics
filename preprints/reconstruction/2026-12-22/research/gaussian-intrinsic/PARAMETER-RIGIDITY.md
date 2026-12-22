# What the vectors define after naming some hidden scalars

**Graviterra · Gaussian flags and reconstruction · Written theorem**

Let $D$ be the completed old Gaussian diagram with graph algebra $A$, and put $K=B(t)$ for the field of one generic scalar. Write $D_1=D_1(K)$ for the full completed enlargement of [UNMARKED](UNMARKED.md), and $C$ for its graph algebra. Work on **any faithful complete interpretation** on $V$, with no cardinality or multiplicity bound. The reference shear is one choice of $t$.

Choose any collection $\mathcal F$ of measurable scalar functions into $K$, interpreted as graphs by [the commutant theorem](ENLARGED-CENTER.md). Use all completed old labels and these graphs to form the finite constructions $\mathcal P$. Write $\mathcal P_\cap$ for their arbitrary intersections, equivalently their countable decreasing intersections. Their rank closure is taken in $D_1$.

**Theorem.** For any set $S$ of fewer than $\mathfrak c$ vector parameters, let $G$ be the old vector automorphisms commuting with $\mathcal F$ and fixing $S$ pointwise. In every finite arity,
$$
        \boxed{\quad Q\in D_1\text{ is }G\text{-invariant}
                          \quad\Longleftrightarrow\quad Q\in\mathcal P_\cap .\quad}       \tag{1}
$$
In the vector language with rational linear operations, the old predicates and the named graphs, the following statements hold even with vector parameters from $S$.

* The first-order definable rational linear subspaces are precisely $\mathcal P$.
* Among $D_1$ labels, those definable using countable conjunctions and disjunctions in $L_{\omega_1\omega}$ are exactly $\mathcal P_\cap$.

Thus adding the vector parameters does not increase either class of labels. Section 4 identifies the scalar part of (1), and [STABILIZERS](STABILIZERS.md) compares it to symmetries acting on the whole ranked diagram.

## 1. Independent lists in every enlarged label

Here is the main step. For each nonzero $Q\in (D_1)_m$ there are $\mathfrak c$ points $x_\alpha\in Q(V)$ such that for every finite list of distinct indices,
$$
     (x_{\alpha_1},\ldots,x_{\alpha_b})\in P
       \quad\Longrightarrow\quad Q^b\subseteq P                 \tag{2}
$$
for each finite construction $P$ over the old labels and **all constants of $K$**. This holds even for $Q$ outside the intersection closure of those tests.

We give details because the usual projection of a free family onto $Q$ need not have a finite-test graph. Let $p\in M_m(C)$ be an idempotent with image $Q$. By the row-kernel test of [NONAMBIENT §5](NONAMBIENT.md), it is enough to arrange
$$
       \sum_\alpha r_\alpha x_\alpha=0
            \quad\Longrightarrow\quad r_\alpha p=0\text{ for every }\alpha
               \qquad(r_\alpha\in A[t]^{1\times m}),              \tag{3}
$$
with finitely many nonzero rows. Indeed one may clear common denominators in $B[t]$ since they are central units in the enlargement.

**Separating coefficients by powers of $t$.** Fix an integer $k\ge1$, a number $J$ of slots, and a matrix $P_k\in M_m(C)$ with graph a finite construction over $K$ and the old labels. For arbitrary columns $b_j\in A^{m\times1}$ and polynomial rows $r_j$ of degree at most $k$, $1\le j\le J$, put $G_j=r_j P_k b_j$. The stacked column $G$ of these operators has image $F\ker M$ with $F,M$ polynomial matrices on $a$ inputs of degree at most $d$, where $a,d$ can be chosen **before** the $b_j,r_j$. Indeed take one common input $v$, impose $u_j=b_j v$ and impose the fixed finite graph of $P_k$ on $(u_j,y_j)$ by polynomial equations with auxiliary variables. Use the readouts $r_j y_j$. Scalar inverse graphs are expressed by swapped polynomial graphs, so these are polynomial presentations.

Take $n\ge\max(1,d)$ and exponents $e_j=j(n+d)$. Then
$$
       \ell(G)\le da/n+2(J+1)\,\ell\left(\sum_{j=1}^J t^{e_j}G_j\right).    \tag{4}
$$
Indeed, on lists of length $n$ satisfying the exact coefficient equations of $M$, the coefficient lists of $t^{e_j}F_j$ occupy disjoint intervals of length $n+d$. Stacking the readouts or summing the shifted readouts therefore gives identical ranks. Apply the lower bound of [COEFFICIENT-EXTREMA §1](COEFFICIENT-EXTREMA.md) to the stack, giving at least $n\ell(G)-da$. Apply the upper bound by output evaluation to the shifted sum, giving at most $(J+1)(n+d)$ times its operator rank. This proves (4).

**Constructing independent points.** Use [NONAMBIENT §§4 and 6](NONAMBIENT.md) to choose $w$ of enlarged support an old summand $eV$ of positive local rank almost everywhere. On the increasing events $Z_k=\{h_e\ge 2^{-k}\}$ choose pairwise orthogonal old idempotents $q_k\le e$ with profiles $2^{-k-1}\mathbf1_{Z_k}$. These fit since at a point first entering $Z_k$ the tail sum is $2^{-k}$. For each $k$, choose old columns $b_{ki}=b_{ki}q_k$ mapping $q_k V$ onto the respective parts of an old equal decomposition of $z_{Z_k}V^m$ into $m2^{k+1}$ summands. Use zero on null pieces.

At level $k$ index $J_k=2^k m2^{k+1}$ slots by pairs $(\eta,i)$ of a $k$-bit string and such an index $i$. Set
$$
                       \xi_k=2^{-k}(1+J_k)^{-3}.
$$
Choose a finite-graph matrix $P_k$ with $\ell(P_k-p)<\xi_k$, by [rank density of finite graphs](COMPLETION-MAP.md). Apply (4) with $J=J_k$ and choose $n_k\ge\max(1,d)$ so large that $da/n_k<\xi_k$. Write $e_{k,\eta,i}$ for the resulting exponents. For each infinite binary string $\alpha$ put
$$
         x_\alpha=p\left(\sum_{k\ge1}\sum_{i=1}^{m2^{k+1}}
                          t^{e_{k,\alpha|_k,i}} b_{ki}\right)w .
$$
The inner sum as a whole factors through $q_k$ and has rank at most $2^{-k-1}$. Thus the column series converges in operator rank. The displayed powers of $t$ are central in $C$.

Suppose the relation in (3) holds. Since the support of $w$ is $eV$, the combined row operator killing $w$ kills $e$. Right multiplication by $q_k$ extracts exactly the $k$-th block. For sufficiently large $k$ the prefixes of the listed indices are distinct and all row degrees are at most $k$. Fill unused slots by zero rows. We obtain
$$
                   \sum_{j=1}^{J_k} t^{e_j} r_j p b_j=0
$$
with the indicated repeated rows $r_j=r_\alpha$ and columns $b_j=b_{ki}$. Replacing $p$ by $P_k$ costs rank at most $J_k\xi_k$. By (4) and changing back in any one slot,
$$
                   \ell(r_j p b_j)\le
                             (2+2J_k(J_k+1))\xi_k .
$$
For each fixed $\alpha$ the images of the corresponding $b_{ki}$ span the whole old restriction $z_{Z_k} V^m$. Summing at most $J_k$ such estimates gives $\ell(r_\alpha p z_{Z_k})\to0$. Since the events exhaust the chamber, $r_\alpha p=0$. This proves (3) and (2). In particular the points are distinct by testing the diagonal.

The same implication (2) holds with $P\in\mathcal P$. Partition the chamber into countably many old events on which all finitely many functions in that construction are constant. On each event apply (2) to the corresponding constant construction restricted there, with the full space off the event. These are finite tests because old event projections are named. Recombine the resulting inclusions.

## 2. Small parameter sets and invariant labels

For a label $Q\in (D_1)_m$, put
$$
        L=\bigwedge\{P\in\mathcal P_m: Q\subseteq P\}.
$$
The points of (2) also satisfy the stronger conclusion $L^b\subseteq P$. Indeed fixing all but one block at zero gives a finite condition on that block, so $Q^b\subseteq P$ implies inclusion of each copy of $L$ and hence of their sum.

The following counting argument will be used twice. Fix any parameter tuple $u\in V^a$ and $w\in V^m$. Among the points of (2), at most countably many indices satisfy
$$
          (u,w+x_\alpha)\in P
                  \quad\text{for some }P\in\mathcal P_{a+m}
                    \text{ with }L\not\subseteq P_v,              \tag{5}
$$
where $P_v=\{v:(0,v)\in P\}$. For finitely many such indices choose witnesses $P_j$. The corresponding list of $x_{\alpha_j}$ satisfies the finite construction
$$
          \exists u'\in V^a,\ w'\in V^m\qquad
                          (u',w'+v_j)\in P_j\quad(1\le j\le b).
$$
Hence that construction contains $L^b$. Intersect the unprojected system with $v_j\in L$. Rank-nullity for the projection onto the parameters $u',w'$ and the projection onto the $v_j$ gives
$$
                 \sum_j(r(L)-r(L\cap(P_j)_v))\le a+m .
$$
Each deficit is positive. Grouping by a lower bound $1/n$ gives countability, with no restriction on the number of available predicates.

For clarity the finite system $\mathcal P$ is homogeneous for partial matches of cardinality below $\mathfrak c$. First suppose $|V|\le\mathfrak c$. Let a rational isomorphism of two subspaces of cardinality below $\mathfrak c$ preserve and reflect every finite predicate on tuples. To extend it to a new vector $x$, impose on its image all positive conditions on $x$ and finite parameter tuples from the domain. Finite lists are solvable by projection of the combined finite construction and the partial match. A solution $w$ of the whole list exists by coset intersection in the complete realization. Its direction $L$ is the intersection of the corresponding vertical labels. Any negative condition with vertical containing $L$ is automatic. If one candidate belonged to the forbidden predicate then every candidate would belong to it. Finite satisfiability of the positives together with that additional membership would transfer to the source. Coset intersection there would contradict its failure at $x$ since $x$ differs from the resulting solution by an element of $L$.

If $L=0$ this finishes the extension. Otherwise apply (2) to $Q=L$, using that $L$ is already an intersection of finite labels, and vary the candidate over $w+x_\alpha$. By (5) at most countably many candidates per fixed parameter tuple violate a remaining negative condition. There are fewer than $\mathfrak c$ parameter tuples in total and hence fewer than $\mathfrak c$ exclusions. Rational preimages suffice to extend the match linearly once such an image has been chosen. The same procedure on the inverse, alternating through the two enumerations of $V$, gives a total automorphism. At each stage before the initial ordinal of $\mathfrak c$ the current domain still has cardinal below $\mathfrak c$. No regularity assumption on that cardinal is needed.

For arbitrary $|V|$ use the cyclic decomposition over $C$ of [MODULES §3](MODULES.md). Each vector uses at most countably many coordinates. Select all coordinates used by either half of the partial match, and enough additional coordinates for faithfulness. For the latter choose a countable subcover of the open cover of $C\setminus\{0\}$ by $\{c:c C e_i\ne0\}$ for the cyclic summands $C e_i$. This is possible since $C$ is rank separable by separability of the old labels and countability of $K$. The selected closed coordinate summand is a faithful complete interpretation of size at most $\mathfrak c$ by cardinality of the algebra and metric completion. Its finite predicates are the restrictions of the original ones by the idempotent descriptions. Apply the preceding match inside it and extend by the identity on the other coordinates. This works because the two coordinate projections split every enlarged label.

Now suppose $Q$ is $G$-invariant. For $Q=0$ the claim is immediate. Otherwise take its points from (2) and any $y\in L$. Apply (5) with both $w=0$ and $w=y$ and all finite parameter tuples from the rational span of $S$. Some single $\alpha$ avoids every exclusion. Then $x_\alpha$ and $x_\alpha+y$ agree on all finite memberships over those parameters. Indeed if the vertical contains $L$, adding $y$ cannot affect that condition. Otherwise both fail by the choice of $\alpha$. The matching argument gives an element of $G$ taking $x_\alpha$ to $x_\alpha+y$. Since $x_\alpha\in Q$, invariance gives $y\in Q$. Hence $Q=L$ and $Q\in\mathcal P_\cap$. The converse holds by literal intersections. This proves (1).

## 3. Definability

Every first-order formula with finitely many vector parameters is equivalent here to a Boolean combination of affine slices of finite labels, that is, conditions $(u,x)\in P$ with $P\in\mathcal P$ and fixed parameter tuple $u$. Atomic formulas have this form by rational linear substitution. For the existential step put the Boolean combination into disjunctive normal form. In a conjunction combine the positives into a single condition $P$ on parameters, retained variables and variables to be removed. A fiber in the removed variables must be nonempty, a finite projection test. It is an affine space with direction $P_v$. It can avoid all finitely many negative tests simultaneously unless it is contained in one of the forbidden fibers. This uses that a rational affine space is never a finite union of proper affine subspaces. For example choose a finite-dimensional affine subspace through one point outside each proposed proper subspace, then multiply affine linear equations vanishing on the proper intersections and use that a nonzero polynomial cannot vanish everywhere over $\mathbb Q$.

Containment in one forbidden fiber $N$ requires $P_v\subseteq N_v$ and nonempty intersection with that fiber. The inclusion is a fixed truth value and the latter is the finite projection of $P\cap N$. This proves the Boolean description by induction.

If the definable set is a rational linear subspace $Q$, one of the nonempty conjunctions must have positive affine space containing $Q$. Otherwise the intersections of these positive spaces with $Q$ would be a finite cover by proper affine subspaces. The selected conjunction lies in $Q$, so that positive affine space itself lies in $Q$, again by excluding the finitely many forbidden proper affine subspaces and $Q$ if it were proper there. It equals $Q$. As it contains zero, its defining parameters may be replaced by zeros without changing the direction, leaving a finite label. Conversely each finite label has a first-order definition by its witnesses.

Finally every $\mathcal P_\cap$ label is definable by a countable conjunction, since decreasing finite intersections suffice by finite rank. Any infinitary formula with the indicated parameters is preserved by $G$. Assertion (1) proves the converse for labels in $D_1$.

## 4. The recovered scalars

For countably many named functions choose representatives and put $L_x=B(f(x):f\in\mathcal F)$ in $K$. For arbitrary $\mathcal F$ use the following countable reduction before making pointwise statements. For each $k\in K$ take the essential union of the events on which $k$ is a rational expression over $B$ in finitely many named functions, with denominators nonzero there. Each union is realized modulo null sets by countably many of its events, by taking increasing finite unions approaching the supremal measure. Since $K$ is countable, the named functions required by all these chosen events form a countable subfamily $\mathcal F_0$. Define $L_x$ with this subfamily. Then $k\in L_x$ on exactly the stated essential union modulo null sets. Every original $f\in\mathcal F$ belongs to $L_x$ almost everywhere, using its countably many possible values. These assertions are made separately for each function, so no simultaneous exceptional set for an uncountable list is required.

For a measurable scalar $c:X\to K$,
$$
 \boxed{\quad
      \Gamma_c\text{ is }G\text{-invariant}
       \quad\Longleftrightarrow\quad
      \Gamma_c\in\mathcal P_\cap
       \quad\Longleftrightarrow\quad
      c(x)\in L_x\text{ almost everywhere}.
 \quad}                                                          \tag{6}
$$
Indeed if $c(x)\in L_x$ almost everywhere, partition into countably many old events on each of which a fixed rational expression in finitely many named functions gives $c$. The graph condition on that event is a finite formula. For a quotient use the linear equation that denominator times output equals numerator times input, restricted by the old event projection. Intersecting these conditions gives the graph.

Conversely suppose the graph is in the rank closure of $\mathcal P$, a weaker hypothesis than membership in $\mathcal P_\cap$. If there were a positive event on which $c(x)\notin L_x$, any one finite predicate could be restricted to this event and then to countably many parts where $c$ and all named functions used by the predicate are fixed constants. On each positive part the value of $c$ is outside the subfield generated by those constants. Inequality (3) of [ENLARGED-CENTER](ENLARGED-CENTER.md) applies there with that subfield as the named ring. Its proof only needs injectivity of the differences of $c$ from the named scalars, true here since distinct constants differ by units. Hence the distance from the graph to the finite predicate is at least the measure of that event, uniformly in the predicate. This contradicts approximation. Together with (1) this proves (6).
