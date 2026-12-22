# Scalar actions in all realizations of a ranked diagram

**Graviterra · Gaussian flags · Written proof**

We ask whether there is a field action in **every** realization. Different realizations may choose different operators, with no compatibility assumed. Even then there is a criterion involving only distinguished binary subspaces. It applies to the complete rank diagram of the [seven Gaussian readings](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/SEVEN.md).

## 1. The test

Take the rank closure $D$ of the input cuts under sums, intersections, rational matrix images and inverse images in all finite arities. Assume the finite relative-dimension axioms, including rank-nullity for rational matrix images, strict additive rank, unary mass one and a complete separable metric on each sort $D_a$
$$
 \rho(P,Q)=r(P)+r(Q)-2r(P\cap Q).
$$
A faithful realization preserves these distinguished objects, operations and ranks, including the completed sorts. We allow a change of the underlying rational vector space. A vector space isomorphism carrying each cut to its mate would already conjugate the cut stabilizers.

Assume the inputs include both upper and lower cuts of a real total $H$ with nonatomic law that splits every input. Each half-line and its complement give a direct decomposition splitting each input into its two pieces. In the seven-reading diagram the total exterior degree has this property and law $N(0,3)$ in bit units. Each input splits on every total-degree interval at finite depth. All four operations respect the splitting, and continuity passes it to $D$. We use half-open intervals since each fixed endpoint is null.

Write $E_{\rm cut}(V)$ for the ring of rational endomorphisms carrying each input cut into itself, and $E_D(V)$ for the ring requiring this in every arity for all of $D$. A unit preserves the corresponding subspaces setwise in both directions. A field or division ring acts unitally.

Define $C(D)$ by two tests on a label $G\in D_2$.

* Its first projection is full and its intersection with $0\oplus V$ is zero.
* For every input cut $A$, the second projection of $G\cap(A\oplus V)$ lies in $A$.

Thus $G$ is the graph of a linear map carrying the cuts into themselves. Addition and composition of graphs use finite rational relations. These tests are independent of the realization.

In fact the map preserves all of $D$. Apply it on tuples, by intersecting with a product of copies of its graph and projecting. This operation on subspaces is nonexpanding in rank distance. It preserves inclusions into the original subspaces on finite terms by linearity and naturality for rational matrices, hence also on limits. Every $D$-endomorphism commutes with this map by preservation of its graph. In particular $C(D)$ is commutative. Invertibility in $C(D)$ can be tested by full second projection and zero horizontal kernel. The image of each distinguished subspace under a distinguished bijection has its original rank by the graph and rank-nullity. Inclusion then implies equality.

**Theorem.** Let $K/\mathbb Q$ be a finitely generated field extension. The following are equivalent.

1. Every faithful realization admits an embedding $K\hookrightarrow E_{\rm cut}(V)$.
2. Every faithful realization admits an embedding $K\hookrightarrow E_D(V)$.
3. $K$ embeds in $C(D)$.

For $K=\mathbb Q(t)$ the test in (3) asks for a single such $G$ for which every nonzero $P\in\mathbb Q[t]$ gives an invertible graph $P(G)$. There is no assumption that the scalar in (1) has a distinguished graph.

**Further conclusions.** One faithful realization simultaneously has the following properties, even for maps required to preserve only the input cuts.

* Every family of endomorphisms whose pairwise differences are units is at most countable. Every division subring is countable and commutative.
* Every commutator $AB-BA$ vanishes identically on some nonzero total-degree interval. In particular a conjugacy $LUL^{-1}=U^3$ for $U\in E_{\rm cut}(Y)$ and an invisible unit $L$ is impossible if $U^3-U$ is injective.

The group of binary relabelings acts on the distinguished sorts. Definition 2.1 of [*Shtukas over Spec Z*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=4) requires an action there. A requirement for implementing vector maps is discussed separately below.

## 2. A small realization detecting graphs

For each complete diagram $B$ as above there is a faithful realization $X$ of cardinal at most $\mathfrak c=2^{\aleph_0}$ such that
$$
 \{T\in\operatorname{End}_{\mathbb Q} X:\ T b=b T\ \text{for every } b\in E_B(X)\}
 =
 \{T:\ \operatorname{graph}T\in B_2\}.                         \tag{1}
$$
Crucially the left side need not initially preserve **any** predicates. We include the proof.

Each sort has cardinal at most $\mathfrak c$ by separability. Products, direct sums and ordinary algebraic ultrapowers of faithful realizations remain faithful with componentwise predicates and ranks assigned from the diagram. In each case witnesses to finite systems of linear equalities and predicate memberships can be chosen componentwise, taking zeros off finite support for sums. In an ultrapower, only membership on an ultrafilter-large set is required. Any set of at most $\mathfrak c$ vectors in a realization sits in a faithful subrealization of that size with restricted predicates. Include witnesses to all failures of inclusion, close under rational span and witnesses for all solvable finite systems with retained parameters, and repeat countably often. Every finite system of homogeneous linear equations and predicate memberships with some variables existentially quantified defines a distinguished predicate by intersections of preimages and projection. Treat any parameters as additional free variables here.

Take a small realization $M_0$ with $x$ in no proper unary predicate, by starting with the product tuple listing all elements of one realization and retaining it in a small subrealization. Consider the list of all linear equations and positive predicate memberships among the vectors of $M_0$, giving each vector a variable. A solution is a homomorphism preserving the predicates by inclusion.

For any small faithful $M$ and $v\in M$, every finite sublist is solvable in $M$ with $x$ sent to $v$. The possible values at $x$ form a unary predicate, full since it contains $x$ in $M_0$. An ultrafilter on finite sublists containing the tails gives maps
$$
       h:M_0\longrightarrow M',\qquad j:M\longrightarrow M',
       \qquad h(x)=j(v)
$$
where $j$ is diagonal into an ultrapower and reflects all predicates. Retain a small subrealization $M'$ containing both images. Likewise if $(x,y)$ belongs to no distinguished total graph, each finite sublist gives a binary predicate at $(x,y)$ with full first projection and nonzero vertical kernel. We may solve it sending $x$ to zero and $y$ to a nonzero vector. The same argument gives a homomorphism $k_y:M_0\to M'$ with those properties.

Let $M_{i+1}$ be the direct sum of these small targets for every $v\in M_i$, including the targets of all $k_y$ at the first step. Put $X=\bigoplus_{i\ge0}M_i$. An endomorphism $T$ commuting with $E_B(X)$ commutes with all summand projections and intertwines all the homomorphisms just constructed, since each can be inserted as a single block. Thus $(x,Tx)$ belongs to some distinguished total graph $G$, or $k_{Tx}$ gives a contradiction. For every $v\in M_i$, the pair $(j(v),j(Tv))=(h(x),h(Tx))$ lies in $G$. Reflection by $j$ gives $(v,Tv)\in G$. This proves (1), the reverse inclusion following by preservation of $G$. All choices used at most $\mathfrak c$ vectors per step.

## 3. A realization constraining arbitrary operators

Partition the total axis into countably infinitely many intervals $I_n$ of positive probability, with endpoints and tails allowed. Restrict $D$ to the summand $H\in I_n$ by intersecting every predicate with the corresponding power of this summand, renormalizing rank. Write $B_n$ for the restricted diagram. Splitting ensures that restriction commutes with the operations relative to this summand. Restricted predicates are themselves distinguished in the original diagram, and the restricted sorts are complete and separable. Take $X_n$ as in (1) for $B_n$, and put $V_n=X_n\oplus X_n$. Write $F_n=E_{B_n}(V_n)$.

We construct a realization $Y$ between $\bigoplus_n V_n$ and $\prod_n V_n$. Its predicates are restrictions of the componentwise predicates in the product, using the indicated restriction of each label to each interval. The intermediate space must still supply all finite witnesses.

Index the intervals by distinct points $q_n$ enumerating the rationals in $(0,1)$. Choose an ultrafilter $\mathcal U$ on the indices containing the complements of all sets whose $q_n$ have nowhere dense closure. This is possible since a finite union of closed nowhere dense sets has empty interior and cannot contain all the $q_n$. In particular every member of $\mathcal U$ has closure containing an open interval in this auxiliary indexing. This indexing has no relation to the sizes or positions of the $I_n$.

For each ordered pair $(x,y)$ in $V_n$ choose, when possible, one image $L_n(x,y)$ of an idempotent in $F_n$ that contains $x$ and omits $y$. List all data
$$
 d=\left(S,\ (x_n,y_n)_{n\in S}\right),\qquad S\in\mathcal U,
$$
for which all those choices exist. There are at most $\mathfrak c$ data since each $V_n$ has cardinal at most $\mathfrak c$. For each datum choose an infinite $A_d\subset S_d$ so that any two $A_d$ meet only finitely. Indeed, by recursion through the initial ordinal of the cardinality of the list, choose distinct real points $z_d$ in the interiors of the respective closures. Fewer than continuum many points have been used at each step. Take $q_n$ along $A_d$ converging to $z_d$. Distinct limits imply the required finite intersections.

Put $L_{d,n}=L_n(x_n,y_n)$ for the indicated pairs. With products supported on the displayed indices, set
$$
  Y=\bigoplus_{n} V_n+\sum_d \prod_{n\in A_d} L_{d,n}.           \tag{2}
$$
The outer sum is algebraic. Along $A_d$ every vector of $Y$ belongs coordinatewise to $L_{d,n}$ with only finitely many exceptions. Each tuple from $Y$ uses finitely many products with only finitely many overlaps. Outside those overlaps and finitely many exceptional coordinates, all its entries at a coordinate lie in the same $L_{d,n}$ or are zero.

This gives full finite witness closure. At a coordinate belonging to one such product, apply the defining idempotent to witnesses in $V_n$. It preserves every predicate, fixes all the parameters there and commutes with rational matrix equations. Take zero witnesses off the supports, and unrestricted witnesses at the finitely many exceptions. The resulting tuples belong to $Y$. Hence all intersections, sums, rational images and preimages are exactly as prescribed. Every strict inclusion is witnessed on some interval, since the total rank of the omitted intervals tends to zero along finite exhaustions. Finitely supported tuples therefore reflect the diagram. We transport its ranks to $Y$ and obtain the same complete ranked structure. This does not assert that arbitrary set-theoretic intersections of vector subspaces compute the lattice meets.

Every $T\in E_{\rm cut}(Y)$ is coordinatewise. It preserves each interval and its complement by the signed total cuts, hence commutes with each coordinate projection. Write $T_n$ for its restriction to $V_n$. For $\mathcal U$-almost every $n$, the map $T_n$ preserves every image of an idempotent in $F_n$. Otherwise on a member $S$ of $\mathcal U$ choose $x_n$ with $y_n=T_nx_n$ separated by such an image. For the corresponding datum $d$, the vector with entries $x_n$ on $A_d$ and zero elsewhere belongs to $Y$, while its image fails membership in $L_{d,n}$ everywhere along $A_d$. This contradicts (2).

For those good indices, preserving the two axes and the diagonal in $V_n$ gives $T_n=b_n\oplus b_n$. Preserving the graph of each $f\in E_{B_n}(X_n)$ forces $b_nf=fb_n$. These are all allowed idempotent images, using $(x,y)\mapsto(x,fx)$ for a graph. By (1) the map $b_n$ has distinguished graph. It preserves the restricted inputs and hence belongs to $C(B_n)$ by Section 1. We have proved
$$
 \boxed{\quad\text{For every }T\in E_{\rm cut}(Y),\quad
 \{n:T_n\text{ is represented by a graph in } C(B_n)\}\in\mathcal U.\quad}    \tag{3}
$$
The good indices can depend on $T$. Every finite list has common good indices. We never intersect countably many members of $\mathcal U$.

## 4. Consequences

Every pair of endomorphisms commutes on the good intervals common to the pair. A commutator in a division subring must vanish since a nonzero element there is injective. For conjugacy by $L$, commutation on a good interval gives $U^3=U$ there.

For a family with pairwise unit differences, fix $n$ and keep only operators for which it is good. Distinct restrictions have injective difference since the whole difference is injective on $Y$. Thus the respective graphs intersect trivially, and their normalized binary rank distance in $B_n$ is two. A separable metric space has at most countably many such points. The union over $n$ is countable.

We prove the equivalence. Clearly (3) of the theorem implies (2) of the theorem, which implies (1) of the theorem. For the converse suppose $K$ does not embed in $C(D)$. The projections associated with measurable total events are distinguished. Approximate each event in probability by finite unions of intervals and use completeness. The projection graphs are obtained from the complementary pairs of summands. All predicates split over each such pair by continuity. These projections commute with every map represented by $C(D)$, and the same assertions hold for the restrictions to any such event.

Call a positive-measure total event admissible if the restriction of $C(D)$ to it admits $K$, meaning that the restricted diagram supports such graphs. Passing to a positive-measure subevent preserves admissibility by restriction, including the graphs of the inverses. Disjoint countable unions preserve it by pasting graphs for each field element. For precision, the finite sums of restricted graphs on disjoint pieces are Cauchy, with rank of the tail bounded by the remaining probability. All graph assertions and field identities hold on every piece and hence on the union, by strict rank and the vanishing remainder in every fixed arity. An arbitrary finite or countable union follows by disjointification, omitting null pieces.

Take a countable union attaining the supremal probability of admissible events, allowing the empty set. Its complement $F$ has positive measure and contains no positive admissible subevent. Partition the total axis into countably many intervals each meeting $F$ in positive measure. Use quantiles under the conditional law on $F$, with successive probabilities $1/4,1/8,1/16,\ldots$ exhausting the lower half, followed by one upper ray of probability $1/2$. This covers the entire axis even if $F$ is bounded. Build (2) for this partition. If $K$ acts in $E_{\rm cut}(Y)$, select a common good index in (3) for a finite list of field generators. All field elements act on this same interval since every cut endomorphism commutes with its projection. Every nonzero polynomial expression in the generators representing a nonzero field element is a distinguished bijection there, so has a distinguished inverse by Section 1. This represents the entire field faithfully on that interval. Intersecting it with $F$ contradicts the choice of $F$. This proves the theorem.

**Reading the test directly from the observed operator algebra.** If every input cut has a distinguished complement, let $A(D)$ consist of all total operator graphs in $D_2$. Then $C(D)=Z(A(D))$. The inclusion in the center follows since a scalar in $C(D)$ preserves all distinguished graphs. Conversely a central map commutes with a distinguished projection onto each input along its chosen complement, so preserves that input. Every weighted cut in the seven-reading geometry has such a complement by using the opposite test in the same frame, or by taking zero or the full space for constant scores.

## 5. Requiring actual binary relabeling maps

For the seven-reading diagram all conclusions also hold when a faithful realization must implement the finite binary relabeling group $\Gamma$ by genuine rational linear maps. Invisible operators still need only preserve the input cuts, with no requirement that they commute with the implementing maps.

Use the regular sum
$$
 \widetilde Y=\bigoplus_{g\in\Gamma}Y,\qquad
 P(\widetilde Y)=\bigoplus_{g\in\Gamma}(g^{-1}P)(Y).
$$
Permutation by left translation implements the action. Each block of a cut endomorphism is a homomorphism from one labeling to another. It preserves every total interval and its complement since the group fixes both signs of $H$. The proof in Section 3 forcing preservation of $L_{d,n}$ used only coordinatewise action and the fact that a map carries $Y$ into $Y$. It applies to every block. On a common $\mathcal U$-large set of indices for any **finite** list of operators, each block therefore has graph in $B_n$, acting identically on the two copies of $X_n$. It carries the source-labeled cuts into the target-labeled cuts.

By the [nonexistence of distinguished intertwiners](INTERTWINERS.md), all off-diagonal blocks vanish on these indices. The diagonal blocks belong to $C(B_n)$ since every labeling gives the same family of inputs. This proves the commutator assertion again. For countability, at a common good index of any two operators, injectivity of their difference implies injectivity of its first diagonal block. The same separated-graph argument applies. For field actions take a common good index for generators. The inverse of a bijective block-diagonal matrix on an interval is block diagonal with the individual inverses. Thus one diagonal block suffices in the argument of Section 4. This carries the equivalence over to the stronger convention.

These arguments compare diagrams with a prescribed relabeling action on the sorts. Naming individual implementing graphs as additional observations is a further expansion of the diagram.

## 6. The construction can preserve literal intersections

There is a possible objection to comparing vector representations using only the distinguished lattice. Its infinite meets need not in general be literal intersections of vectors. The countermodel above can be required to preserve **every** such intersection, just as the original function model does. It suffices to change the small auxiliary realization in Section 2.

Call a representation intersection preserving if the intersection of the interpretations of any collection of labels in the same arity is the interpretation of its meet. Equivalently, each tuple has a **least** distinguished label containing it, called its support. In a complete finite ranked diagram an arbitrary meet is the limit of a decreasing sequence of finite meets. Take a sequence with ranks tending to the infimum over finite meets and use cumulative intersections. Strictness and continuity show that its limit is the desired meet. In the original function realization, if a tuple lies in each such finite meet $P_j$ and $P$ is the limiting meet, the normalized log size of its attained cosets modulo $P$ is at most $r(P_j)-r(P)$ for every $j$. This tends to zero, which is exactly membership in $P$. This applies also when restricting to a closed subdiagram.

Use the [tuple construction](EXTENSION.md#3-realize-the-rank-limit), starting from any coherent system of joint labels. Give the finished model one additional independent initial tuple for every label to ensure faithfulness. Every tuple of formal vectors has a least label, its assigned joint label or the rational image of that label. The witness construction never changes a previously assigned label. Separable sorts and at most $\mathfrak c$ initial variables keep cardinality at most $\mathfrak c$.

Take $M_0$ of this form with one symbol $x$ assigned the full unary label. In any intersection-preserving realization, joint supports project to supports of the projected tuples. Indeed the image of the support contains the projected tuple. Conversely the preimage of any label containing that tuple contains the original tuple and hence its entire support. This works for every rational matrix. We can therefore take all vectors of any such model as formal variables with joint labels given by their supports.

Here are replacements for both maps used in (1).

* For $h(x)=j(v)$ take disjoint lists of variables for $M_0$ and $M$, with their support labels. For finite lists including $x$ and $v$ take the product of the two labels and impose equality of those coordinates. These joint labels project coherently by the fiber product identity. Lists omitting one of the variables receive the corresponding projections. The $M$ labels stay unchanged because the support at $x$ is full. The $M_0$ labels can only decrease. The resulting maps preserve linearity and memberships, and $j$ reflects memberships.
* For $k_y$ restrict every finite joint label containing $x$ to the equation $x=0$, using projection for shorter lists. The assignments are coherent. The old support of $(x,y)$ has full first projection. If no distinguished total graph contains the pair, this support has nonzero vertical kernel. Consequently the new support at $y$ is nonzero, while $x$ becomes zero. As before complete the witness construction.

Thus the direct sum construction in Section 2 can use intersection-preserving targets throughout. Direct sums have this property componentwise. In (2) the interpretation is the restriction of a product interpretation. Restriction of the diagram to any fixed total interval commutes with arbitrary meets by the finite-meet approximation just proved. Hence $Y$ preserves literal intersections too, as does its finite direct sum with relabelings. The proof of (3) and all its consequences are unchanged.

**Size.** Both the original seven-reading model and the countermodel just constructed have rational Hamel dimension exactly $\mathfrak c$. The upper bounds follow from sequences of finite functions for the former and the cardinal bounds in Sections 2 and 3 for the latter. The original contains a nonzero vector space over $\mathbb Q_2$. In the latter, in one interval use $x$ in no proper unary label. Its images by the continuum many distinct nested total projections there are distinct. Otherwise the kernel of the nonzero difference of two projections would be a proper label containing $x$. Thus the space has cardinal at least $\mathfrak c$, giving the dimension assertion over the countable field $\mathbb Q$. By transporting along an arbitrary rational isomorphism one can even use the same underlying rational vector space.

For this construction the **vectors** are [incomplete in the least-support metric](COMPLETE.md). For complete realizations see the [comparison on the raw cuts](CUTS.md) and the [classification on the ranked labels](MULTIPLICITY.md). The rank metrics on all the distinguished sorts are complete throughout.
