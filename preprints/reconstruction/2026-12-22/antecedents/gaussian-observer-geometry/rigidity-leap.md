# Gaussianity as an extremal property of linear rank data

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Written theorem.** Work over a fixed field $K$ on the unrestricted coordinate universe of [Definitions 2.1–4.1](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=4). A **weak object** satisfies (O1)–(O7) with (O3) deleted. In particular it has the entire matrix replication identity (O7). A **full object** satisfies all seven axioms. Neither definition here includes the additional arithmetic axioms.

Record the ranks of intersections of cuts in any finite number of disjoint blocks, using **at most two paths in each block**. Call this the table of an object. The following characterization applies to all fields. The effective statements below use $K=\mathbb Q$.

1. The weak tables form a compact convex set given by projection of **linear rank constraints**. Its extreme points are exactly the full tables. Every weak table has a unique representation as a regular Borel probability mixture of full tables.
2. In any full object, the joint laws of the pairs on disjoint blocks are independent, including all their finite grids of cuts. This conclusion uses no separate axiom of independence of matrix constructions.
3. To decide whether a proposed covariance occurs, it suffices to minimize a single linear functional of two entries of a weak table. If the minimum is zero, a full object realizes that covariance. In particular, linear optimization over the weak tables gives the exact minimum and maximum of the AND pairing over full objects, when the class is nonempty.

This gives an exact criterion, without solving the resulting infinite linear optimization. It does not show whether the AND pairing is unique. The distinction between a pair on each of several disjoint blocks and three arbitrary paths on one block is essential.

## 1. The two ranks used in the test

For independent fair bits $Z,W$ and $X=Z\land W$, put $h=H_2(1/4)$ and $k=[X,Z]$ in bits. In a weak object write
$$
R_i=F_{X_i}^0\cap F_{Z_i}^0,\qquad r=\dim R_1,\qquad q=\dim(R_1\cap R_2),
$$
where the second experiment is a copy on a fresh block. For a proposed value $b\in[-\sqrt h,\sqrt h]$ let
$$
u(b)=\tfrac14+\frac{1}{2\pi}\arcsin\!\left(\frac b{\sqrt h}\right).
$$
In a full object $r=u(k)$ by the angle of two Gaussian half-planes. We will prove $q=r^2$ there. The promised test is
$$
\boxed{\quad b\text{ occurs in a full object}\quad\Longleftrightarrow\quad
\min_{\text{weak tables}}\big(q-2u(b)r+u(b)^2\big)=0.\quad} \tag{1}
$$
An empty feasible set has infimum $+\infty$. For the endpoints, just minimize and maximize $r$, then invert $u$. The use of $q$ in (1) also detects gaps between attainable values, if any.

## 2. Equality of pairings forces compatibility of cuts

We use the [two-flag interpolation proof](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-independence/REDUCTION.md#1-interpolation-in-the-rank-lattice) with the rank pairing written $[\, ,\, ]$. It does not assume Gaussianity. Denote twice a midpoint by $\boxplus$. We need the equality case of superadditivity.

Say a finite family of flags admits common splittings if every finite selection of cuts can be split simultaneously as coordinate subspaces, with distinguished sums of the intersection rectangles for upper sets of the score grid. The summands of a splitting need not be distinguished. The ranks of the upper sets are sums of nonnegative cell masses, found by successive rank increments. Consistency on refining the grid follows by taking differences of rectangle ranks. This gives a joint score law by the ordinary distribution function construction, since the ranks are continuous along nested limits. Two flags always have this property. On such a grid sums of flags have the sums of the scores, by the two-flag formula and approximation. More explicitly, positive linear combinations rounded on finer finite grids converge in mean square to the corresponding sums. The upper cuts are obtained by countable joins of rectangles strictly above a level, followed by taking levels increasing to the desired level. This includes boundary atoms.

For a distinguished subspace $B$ and a flag $L$ of finite second moment write
$$
D_L(B)=\int_{\mathbb R}\left(\dim(B\cap L^a)-{\bf1}_{a\le0}\dim B\right)\,da.
$$
This is the sum of the scores on $B$ with their rank multiplicities. Equivalently it is the pairing of $L$ with the flag of scores $1$ on $B$, $0$ elsewhere.

**Equality lemma.** Let $L_i$ admit common splittings, and let $L$ be their sum on the common grid. Then
$$
\Delta(B)=D_L(B)-\sum_i D_{L_i}(B)\ge0.
$$
If $\Delta(B)=0$, intersection with $B$ distributes over sums of upper-set spaces on any finite grid of the $L_i$. If $[L,H]=\sum_i[L_i,H]$, this holds for every cut $B=H^a$.

**Proof.** First round and clip the $L_i$ on finite grids. Write $V_I$ for the space of an upper set $I$, and $f(I)=\dim(B\cap V_I)$. This is supermodular. Order the cells by decreasing sum of scores, respecting the grid order in ties. Let $b_c$ be the increase of $f$ on adding cell $c$ to the preceding prefix. It lies between zero and the cell mass by modularity. For every upper set $I$,
$$
d(I)=\sum_{c\in I}b_c-f(I)\ge0.
$$
Indeed, restrict the order to $I$. Each increase can only decrease by supermodularity. The deficit is zero on prefixes, including the total. Summation by parts expresses the rounded $\Delta$ as the sum over $i$ of the integrals of $d(\{L_i\ge a\})$ over $a$, with rounded scores. This proves the inequality. Also
$$
d(I\cup J)+d(I\cap J)\le d(I)+d(J).
$$

For the limiting assertion take successive finite roundings with mesh tending to zero and clipping levels tending to infinity. Include any fixed finite cut levels in each grid and round down between levels. The rounded $\Delta$ converges by mean-square convergence and the pairing bound against the fixed indicator of $B$. If the limit is zero, each individual cut deficit tends to zero. At a fixed threshold $a$, compare the deficit to its average over $[a-\epsilon,a]$. Its variation there is bounded by twice the marginal mass in $[a-\epsilon,a)$, since $b_c$ is bounded by the cell mass and the change in $f$ satisfies the same bound. The grid contains $a$, so even an atom at $a$ contributes nothing to this variation. First use the vanishing integral, then let $\epsilon$ decrease to zero. The union and intersection inequality gives the same conclusion for any finite upper-set expression in the fixed cuts. Thus $f$ is modular on those expressions. The inclusion
$$
(B\cap V_I)+(B\cap V_J)\subseteq B\cap(V_I+V_J)
$$
is equality by ranks. Finally $[L,H]-\sum_i[L_i,H]=\int\Delta(H^a)\,da$ by summation by parts, or clipping $H$ and passing to the limit. The whole-space contributions cancel. The integrand is nonnegative and left-continuous by rank continuity and the finite second moments. This proves the last assertion. $\square$

## 3. One joint law for lists of disjoint pairs

Take arbitrary pairs $(X_i,Y_i)$ of path flags on mutually disjoint blocks. Throughout this section the object can be weak. The [product isometry](channel-leap.md#2-reciprocal-weights-force-the-product-law) uses no (O3) in the forward direction. In particular, for $L=\boxplus_i X_i$, $M=\boxplus_i Y_i$,
$$
[L,M]=\sum_i[X_i,Y_i]=\sum_{i,j}[X_i,Y_j]. \tag{2}
$$
The last equality uses disjoint orthogonality. All sums on disjoint supports are path images by (O5).

Each list separately admits common splittings. Indeed add one flag at a time. Disjoint orthogonality gives the equality lemma for the earlier sum against the new flag. Thus each new cut distributes over the earlier grid. Here is the rank argument for combining grids, also used below. If $V_I$ is the earlier grid and $W_J$ a single chain, $f(I,J)=\dim(V_I\cap W_J)$ is separately modular. This gives nonnegative masses on product cells by taking differences in the two indices. For principal ideals including cells $c,d$ and their immediate deletions, these differences are the ranks of the intersection rectangle modulo the sum of its two predecessor rectangles, by modularity. A predecessor here means the principal ideal with its last cell removed. Distribution of intersection over sums identifies these predecessors with sums of earlier rectangles. The bounds on the rank increments in any order respecting predecessors therefore add to one. The actual increments also add to one. All bounds are equalities, so choosing complements to the predecessors in each rectangle gives a common splitting. This argument applies to two grids whenever the distribution property holds in both directions. For a chain the property in its own index is automatic.

By (2) and superadditivity there is equality separately in the comparisons of $L$ against each $Y_j$, of $M$ against each $X_i$, and of $M$ against $L$. Consequently $D_L$ and each $D_{X_i}$ are modular on the upper-set spaces of the $Y$ grid, by the equality lemma applied to their cuts and then integration. Their difference $\Delta$ is thus modular there. It is nonnegative and vanishes on every generating $Y_j$ cut, so it vanishes on all those upper-set spaces by closing under unions and intersections. The equality lemma gives distribution against the entire $X$ grid. Interchanging the lists gives the reverse distribution. The preceding rank argument now splits the two grids together.

It follows that these pairs have a genuine joint score law given by intersection ranks. It is consistent under taking sublists and invariant under permuting identical blocks. Moreover **normalizing a sum of $m$ fresh copies of each pair preserves the entire joint law**, with separate copy counts allowed. Indeed (O7) preserves every finite construction rank on the indicated cuts, not only a single sum. To see this, express a construction by a finite list of variables in individual cuts or the full space, homogeneous scalar linear equations, and projection onto output variables. The dimension before projecting is the sum of the variable-domain dimensions minus the column-image rank. Subtract the dimension with the output set to zero to compute the projection rank. The full space is the zero-path cut at zero. This proves the assertion by (O7). The normalized scores really are sums on the joint grid by (O5) and the grid formula.

## 4. Exchangeability and the role of Gaussianity

For one fixed pair of paths take as many fresh copies $(X_i,Y_i)$ as needed. The variables $X_i$ alone are independent centered normals. Every positive linear combination is Gaussian of the prescribed sum of variances with squared coefficients, by (O2), (O4), (O5) and the common grid. The joint moment generating function is finite everywhere by the Gaussian marginals and Hölder's inequality. Its agreement with the independent one on the positive orthant gives agreement everywhere by analyticity. The same holds for the $Y_i$.

**If the single pair is jointly Gaussian, its replicated pairs are independent.** We give details because exchangeability alone does not imply this. For fixed $a,b$ put $Z_i=aX_i+bY_i$ and $\sigma^2=\mathbb E Z_i^2$. Use $N=m^4$ copies and set $V_N=N^{-1}\sum Z_i^2$. The empirical mean has second moment $O(1/N)$ by the preceding marginal independence and Cauchy's inequality. Sample $m$ indices without replacement. The normalized sum of the sampled $Z_i$ has the original law by exchangeability and replication. Sampling with replacement changes any bounded characteristic function by $O(m^2/N)$ by the collision bound. Conditionally on the list the latter characteristic function is
$$
\left(\frac1N\sum_{i=1}^N e^{it Z_i/\sqrt m}\right)^m
=e^{-t^2 V_N/2}+o_{L^1}(1).
$$
Indeed Taylor expansion has a remainder inside parentheses bounded by $|t|^3\sum_i|Z_i|^3/(6Nm^{3/2})$. The empirical linear term multiplied by $m$ tends to zero in mean square, the remainder multiplied by $m$ tends to zero in mean, and $V_N$ is tight. The exponential approximation follows in probability and then in mean by boundedness.

For a Gaussian pair the expected left side tends to $e^{-t^2\sigma^2/2}$. Since $\mathbb E V_N=\sigma^2$, strict convexity implies $V_N\to\sigma^2$ in probability. For instance subtract the tangent line of $v\mapsto e^{-v}$ at $\sigma^2$ and take $t=\sqrt 2$. The nonnegative remainder has a strictly positive lower bound off any neighborhood of $\sigma^2$ on $[0,\infty)$. Repeat the sampling argument with a fixed number of disjoint groups of $m$ indices and different coefficients $a,b,t$ in each. With replacement the conditional characteristic functions multiply. The limiting product is the product of the single-pair characteristic functions. Replication of the whole list identifies the limit with its original law, proving independence.

In any weak object a Gaussian pair is therefore independent of every list of pairs on distant blocks. For a rectangle event $E$ in the given pair and an event $B$ in the list, copy the pair $n$ times off the list. By symmetry
$$
\Pr(E_1\cap B)=\mathbb E\!\left[{\bf1}_B\,n^{-1}\sum_i{\bf1}_{E_i}\right]\longrightarrow\Pr(E_1)\Pr(B).
$$
The variance of the average is at most $1/(4n)$. This proves the second assertion of the theorem by induction in a full object.

Two classes of Gaussian pairs are always available. Pairs in (O2) are prescribed. For two paths on disjoint supports, positive linear combinations are Gaussian with the independent variance by (O5), so the same moment generating function argument gives the independent Gaussian joint law.

## 5. Restricting and taking a quotient

Choose a fresh block with two paths and let $C$ be the intersection of one cut of each. Suppose $0<c=\dim C<1$. Reserve this block, identifying the remaining coordinates with the full universe by a bijection preserving alphabet sizes. There are two new weak objects. In $C$ take cuts $D\cap C$, and in $W/C$ take cuts $(D+C)/C$, where $D$ runs over cuts from the remaining coordinates. Normalize ranks by $c$ and $1-c$ respectively.

For clarity, the distinguished subspaces in each arity $d$ are the intervals below and above $C^d$, the latter viewed modulo $C^d$. These are closed under the required operations in the corresponding ambient spaces. For example a restricted preimage is intersected with $C^d$ and a quotient image has the target $C$-power added. Relative ranks are the old relative ranks on the intervals divided by the normalization. The matrix dimension identity on the quotient follows by adding the target power to the image and using the old identity against a space containing that power. The monotone-limit and separation laws pass to both intervals. Permutations away from the reserved block preserve $C$. Matrix replication passes by the finite-construction argument of §3, keeping the two spectator cuts on an additional block with copy count one.

On **every** list of disjoint pairs the new tables are the ordinary conditional laws on $C$ and its complement. This follows from the joint finite splittings of §3 including the spectator pair. In particular the quotient respects intersections of these cuts, which need not hold for arbitrary subspaces. By §4 the prescribed Gaussian pairs and all disjoint pairs keep their laws. Thus the cuts give filtrations by monotonicity, the unchanged marginal ranks and strict rank continuity. They satisfy (O2) and have zero pairing on disjoint supports. The [rank interpolation reduction, §§1–2 and 5](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-independence/REDUCTION.md) gives (O4)–(O6) from exactly these conditions. This verifies the weak-object assertion. The old table is the convex combination of these two tables with coefficients $c,1-c$.

At an extreme weak table the two conditional tables therefore agree with the original. Thus a rectangle in any one pair is independent of any list of other disjoint pairs. The cases $c=0,1$ are immediate. Induction gives independent copies of every pair. By replication the normalized sum of arbitrarily many independent copies has the same law as that pair. The ordinary central limit theorem applied to all linear combinations now proves (O3), including singular cases.

Conversely a full table is extreme. In a nontrivial convex decomposition into weak tables consider any single-pair rectangle with probabilities $p,p_1,p_2$. In each weak table the probability of its occurrence in two distinct replicas is at least the square of its probability, by nonnegativity of the variance of the average of $n$ exchangeable indicators as $n\to\infty$. In the full table it is exactly $p^2$. Strict convexity therefore forces $p_1=p_2=p$. Both component tables have all the same Gaussian pair laws and hence by §4 agree on every list.

## 6. Why the weak constraints really are linear and compact

Use formal subspace terms in every finite arity, starting with the single cuts, zero and whole spaces and closing under sums, intersections, matrix images and inverse images. Use one scalar $d(A)\in[0,n]$ per term in arity $n$. Write $e(A,B)=d(A)-d(A\cap B)$. Impose the following closed linear conditions.

* Dimensions of zero and whole are $0,n$. Impose monotonicity for universally valid inclusions of terms, modularity, and $e(tA,B)=e(A,t^{-1}B)$ for every scalar matrix. Impose the triangle law for $e$ and nonexpansion in each argument of each of the four operations. Identify universally equal terms. A universal identity here is one valid for arbitrary subspaces substituted for the cut symbols in ordinary vector spaces over $K$.
* Require $e=0$ for each directed nesting of cuts. Require invariance of all term dimensions under simultaneous relabeling. Impose the Gaussian rectangle ranks in (O2) and the independent Gaussian rectangle ranks on disjoint supports. Finally impose (O7) exactly.

All these constraints hold in a weak object by modularity, the matrix identity and the preceding arguments. There is **no constraint prescribing a Gaussian of unknown covariance**. In particular all right-hand sides are fixed.

For sufficiency, identify terms at zero symmetric rank distance $e(A,B)+e(B,A)$ and complete in this metric. The operations and ranks extend continuously. Universal identities still hold, the order is exactly $e=0$, and rank is strictly increasing because a comparable pair has distance equal to its rank difference. Bounded monotone chains are Cauchy, giving the required monotone limits.

Here the completed sorts can be realized by actual subspaces. We spell out the argument from [the type construction in §3 of the extension theorem](https://github.com/graviterra/mathematics/blob/479af73eb082960b0f20e248779c6f71a94e5496/preprints/gaussian-flags/threshold/Extension.md#3-a-rank-limit-represented-by-actual-vector-spaces) so no finite-dimensional approximation assumption enters. A tuple of symbols is assigned a type in its arity, compatible with taking all finite projections. Start with a tuple of each type and use products between separate tuples. Linear combinations take the matrix image type. For every tuple $b$ whose type is contained in $t(U)$, add a fresh tuple $y$ with type contained in $U$ and $ty=b$. On each finite old list containing the variables in $b$, intersect its product with $U$ with this linear equation. The projection back to the old list is unchanged by the universal identity
$$
\operatorname{pr}_1\{(z,y)\in A\times U:\ sz=ty\}=A\cap s^{-1}(tU).
$$
Use distinct witnesses for distinct requests, imposing any finite list simultaneously. Projections to smaller lists agree by the same identity and projection past constraints on retained variables. These are universal term identities, so they hold after completion. Repeat in countably many rounds. Quotient the free vector space on the symbols by combinations of zero type. Such combinations form a subspace by the product and image identities. A zero-type change of a tuple leaves its type unchanged, since the joint type with the change lies in the product with zero. Interpret $U$ by all tuples of type contained in $U$. This is a subspace by the product and image laws. Intersections and preimages follow from the definitions, images from the witnesses and sums from images of products. The initial tuple of each type reflects inclusion. This realizes the completed structure with the stipulated ranks. Relabelings act on its distinguished subspaces, as required in the definition of a morphism.

The given nested cuts have the prescribed marginal ranks. They are left-continuous with the correct end limits by rank separation, and are square integrable. As in §5, (O2) and disjoint zero pairing give (O4)–(O6). We have constructed a weak object. Compactness and convexity of the weak tables follow by projection from a closed subset of the product of the bounded rank intervals defined by linear constraints.

### Countable linear programs over the rationals

For $K=\mathbb Q$ one may use only real algebraic jump times and thresholds. These include all normalizations in replication. To extend, approximate the finitely many ordered jumps of a path on its chain. The chain metric makes the approximations Cauchy. For nonzero variance the cuts are Cauchy in rank distance at each level by the two-flag law, since mismatch is bounded by the marginal mass in a window of radius $\epsilon$ plus squared distance divided by $\epsilon^2$. The same argument permits moving thresholds and shows independence of the approximation, including extension to larger supports by inserting the unused zero jumps. A zero path is kept identically zero. The limiting cuts give the laws by rank continuity. For every finite replication test approximate the input jumps simultaneously, preserving all equalities and order relations needed to describe the sums, including relations after fixed algebraic scaling. Zero outputs have only zero input paths on their disjoint blocks. Thus the tests pass to the limit. Relabeling passes likewise. If an inadmissible path value is needed, assign zero on the invariant complement.

Universal term inclusions are decidable here. Translate the antecedent to an existential homogeneous linear system with named predicate memberships. Form the finite rational vector space on its variables modulo the equations, with each predicate interpreted as the span of its demanded tuples. This is a finite test of the consequent by linear algebra. Every actual witness is a linear image of this test preserving the predicates and all positive existential constraints. Conversely the test itself supplies the antecedent witness. This proves exactness of the decision. Gaussian constants admit rational enclosing intervals shrinking to zero, for example by truncating a standard two-dimensional normal to a square, bounding the tails and integrating on a refining rational grid. Boundary lines have zero mass for nonconstant marginals. Zero marginals are handled literally. Thus increasing finite lists of rational linear constraints, with successively tightened outer enclosures, give the exact limiting extrema by compactness. No convergence rate or practical size bound is asserted.

## 7. The spectrum

Every continuous affine objective on the compact weak tables has an extreme minimizer. For a direct argument pass to the minimizing face, then maximize successive table coordinates on nested compact faces until all coordinates are fixed. With an uncountable index take intersections at limit ordinals. In particular the minimum in (1) is achieved at a full table. There its objective equals $(u(k)-u(b))^2$. This proves (1), and the same argument for $\pm r$ proves the endpoint assertion.

Finally the full tables are closed, since their Gaussian pair laws are closed under limits with fixed marginals and their list probabilities factor. The weak tables are the closed convex hull of this compact subset. Otherwise a finite-coordinate separating linear functional would have an extremum missed by all full tables. Thus every weak table is the barycenter of a probability measure on the full tables, by compactness of probability measures on a compact space. The measure is unique among regular Borel probabilities. Indeed products of single-pair rectangle coordinates on full tables are exactly the coordinates obtained by moving the pairs to disjoint copies. All polynomial moments are therefore fixed by the weak table, and these coordinate polynomials separate full tables and are uniformly dense in the continuous functions. This proves the mixture assertion.

The theorem concerns the specified tables. It does not classify the ranks of unrestricted constructions with three or more paths on a single block. No Lean verification is claimed.
## 8. A single test for uniqueness

Assume the class is nonempty at the fixed field, and write $k_-,k_+$ for the extremal full AND pairings. Put $a=u(k_-)$ and $b=u(k_+)$ using §1. Then
$$
 \boxed{\displaystyle
 \max_{\text{weak tables}}(q-r^2)=\frac{(b-a)^2}{4}.}
$$
In fact write a weak table as the mixture of §7. If $U$ is the median intersection rank of the sampled full table, then $U\in[a,b]$, $r=\mathbb E U$ and $q=\mathbb E U^2$. The expected value of $(U-a)(b-U)$ is nonnegative, giving $q-r^2\le (b-r)(r-a)\le(b-a)^2/4$. The equal mixture of the two extremizers attains equality.

Consequently the full pairing is unique exactly when the two replicated median-intersection events factor in **every weak table**. A single weak table with strict positive excess would certify distinct full pairings, even if its own pair law were non-Gaussian. The quantifier matters. Testing only full objects always gives zero, regardless of uniqueness.

Over the rationals there is a further conditional consequence of §6. If the full pairing exists and is unique, it is computable. Optimize $r$ in both directions on successive finite rational outer approximations, retaining prior constraints. The intervals shrink to the common value by compactness. Given any target precision, stop once the inverse $u^{-1}(r)=\sqrt h\sin(2\pi(r-1/4))$ ranges over an interval narrower than that precision, using certified rational bounds and $0\le r\le1/2$. This is a termination guarantee under the stated hypothesis. No finite stage here proves that hypothesis.

