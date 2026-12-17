# The three-dimensional lift and its mixed contractions

This is a proposed written reduction for 123 vertices. It uses the private-site lift of the four-carrier argument and the annihilator restriction of the 124-vertex argument. It has not been formalized. It addresses the case in which the exposing forms span all six dimensions.

Let $V$ be the six-dimensional homogenized space and $S$ the entire three-dimensional quartic quotient. Let $T:S\to\operatorname{Sym}^4 V$ be the linear lift. Choose one relative-interior lattice site $q_i$ of each maximal marked face $F_i$, writing $q_i$ also for its homogenization. Let $s_i$ be its class and $f_i$ the corresponding exposing form normalized at a common interior point. Thus

$$
 T_i=T(s_i)=q_i^4+\sum_{x\in U_i}c_{ix}x^4,\qquad f_i T_i=0,\qquad f_j(q_i)>0\quad(j\ne i).
$$

Here products of forms with tensors mean contractions. The normalized forms are distinct exposed vertices, so any three are linearly independent. Assume $\langle f_i\rangle=V^*$. Group the faces by the projective points $[s_i]\in\mathbb P(S)$, called tags. Write $M$ for the number of faces and $d$ for the number of distinct tags. We show that $M\ge11$ forces the chosen classes to span $S$.

Define $K_i=\{f:fT_i=0\}$, $A_i=K_i^\perp$, and $m_i=\dim A_i$. The tensor belongs to $\operatorname{Sym}^4 A_i$. Call it low if $m_i\le3$. The annihilator restriction from the 124-vertex argument applies to the individual lifted expression, independently of the dimension of $S$. For a low tensor $q_i$ and every vertex with nonzero coefficient lie in $A_i$. In particular the tag of a low tensor is unique. Every tag occurs at most twice, since three occurrences would put three independent forms in $K_i$ and hence force the tag to be unique.

## A low tensor forces a projective line

**Proposition.** Suppose $d\ge6$ and $T_i$ is low. There is a line containing all other tags with at most two exceptions. Each exceptional tag group can be deleted only at the cost of lowering the span of the normals. If deleting any one other group preserves that span, all other tags are collinear.

First note the general identity

$$
 f_j f_k f_l T=0 \quad\text{if }s_j,s_k,s_l\text{ are independent}.
$$

Indeed the map vanishes on each member of a basis. For two distinct tags on the line $L= [s_j][s_k]$, the map $f_j f_k T$ vanishes on their plane in $S$, and its quadratic values are supported on

$$
 A_L=\{v\in V:f_l(v)=0\text{ for all tags }[s_l]\notin L\}.
$$

There is a quadratic separating $q_i$ from the vertices with nonzero coefficient in its lifted expression. There are at most four of them in an affine space of dimension at most two. No line through $q_i$ contains more than two such vertices. Partition the difference vectors into two independent sets by the Rado–Horn theorem, then multiply the two affine separators and homogenize. Thus some contraction of $T_i$ by a quadratic gives $q_i^2$. Consequently

$$
 f_j f_k T_i\ne0\qquad(j,k\ne i).
$$

In particular no line through the low tag contains two other distinct tags. For every line determined by two other tags there is a nonzero vector of $A_i$ supported on that line in the normal coordinates. Indeed $f_j f_k T_i$ is a nonzero quadratic on $A_i\cap A_L$. Contract it by a form giving a nonzero vector.

Let $P$ denote the set of the $d-1\ge5$ other tags. Regard $A_i$ as a subspace of normal coordinates grouped by $P$ via $v\mapsto(f_j(v))_{j\ne i}$. This is injective since $f_i$ vanishes on $A_i$ and the forms span. Every group projection is nonzero by $q_i$. Call a group essential here if some nonzero vector of $A_i$ is supported on that group alone. Such a group is essential also for the entire normal span. Write $e$ for their count. Their witnesses are independent on disjoint supports, and $e\le2$ because $m_i\le3$ and there are at least five nonzero projections.

Delete the essential coordinates, leaving a space of dimension at most $3-e$ with nonzero projections on the remaining tags. Each determined line avoiding the essential tags still supports a witness, and that witness is nonzero on at least two groups, since those groups were nonessential before deletion.

**Two essential groups.** The projected dimension is one. A determined line avoiding the two essential points must contain every remaining point. If the remaining points were noncollinear, the three side lines of a triangle of them would each have to contain an essential point. No essential point could serve twice, a contradiction.

**One essential group.** The projected dimension is at most two. Any two distinct determined lines avoiding the essential point cover all remaining points, since their witnesses are independent. Indeed the lines share at most one point, whereas each witness uses at least two. If there are three such lines, every remaining point lies on at least two of them, leaving at most three points in place of at least four. A noncollinear remaining set would give at least two such lines by taking a triangle. With exactly two, each must have a remaining point outside the other. All pairs across these two disjoint parts must join through the essential point. Fixing one member of each part in turn forces each part to be a singleton. Their intersection adds at most one point, again a contradiction.

**No essential group.** For each $p\in P$ there is a basis of the restricted forms on $A_i$ avoiding the group at $p$. Every determined line through $p$ must contain a basis group by the support witness. Thus each point has at most three incident lines. If $P$ is noncollinear every line contains at most three points by viewing it from outside. Hence $|P|\le7$.

* At five points each point must lie on a triple. There are exactly two triples meeting at a point, because three distinct triples would use at least six points. The four lines between the two outer pairs are ordinary, meaning they contain only their endpoints in $P$. Take the three witness vectors of a spanning tree in this complete bipartite graph on the four outer points. They are independent by inspecting a leaf at each step, since each witness is nonzero on both endpoints. These three vectors span $A_i$ but vanish on the central group, impossible.
* At six points every point belongs to two triples and one ordinary pair. The three disjoint ordinary pairs give a basis of witnesses. Any nonzero combination contains a whole ordinary pair in its support, so no triple can support a witness.
* At seven points every pair is on a triple. Choose three noncollinear points as coordinate points. The seventh point off their three sides can be scaled to $(1,1,1)$. The lines from it to the three coordinate points force the three remaining points to be $(1,1,0),(1,0,1),(0,1,1)$. These would have to be collinear by the triple condition, but their determinant is nonzero over $\mathbb Q$.

This proves the proposition.

**Further consequences.** With $d\ge6$, if $i,j$ are distinct low tags then $j$ is essential on $A_i$. Otherwise a basis on $A_i$ avoiding $j$ must meet the $d-2\ge4$ distinct ordinary lines from $j$ to the other points of $P$, impossible for a basis of size at most three. Thus at most three tensors are low, and if two or more are low all their normals are coloops, meaning deletion of an individual normal lowers rank.

Also let $K=\{f:fT=0\}$. If $\dim K\ge2$, all normals outside $K$ give low tensors. If $\dim K\ge3$, all are low, forcing $M\le5$ by the preceding paragraph. If $\dim K=2$, at most two normals are in $K$. For $d\ge6$ this would give $M\le5$, impossible. For $d\le5$ every repeated tag is confined to those at most two normals, so $M\le6$. In particular $M\ge7$ implies $\dim K\le1$.

**Why the tags span for $M\ge11$.** There are then at least six tags. If all belong to a line, no tensor can be low, since the mixed contraction from two other tags would vanish on the line. Restrict $T$ to its two-dimensional parameter plane. The common annihilator $K'$ of the restriction has dimension at most one. Otherwise any normal outside $K'$ would give a low tensor, and one exists since the forms span and the lift is injective. The spans of distinct groups are independent modulo $K'$. Indeed mixed contractions between groups vanish on the plane. In a relation among group spans modulo $K'$, contracting by any one group leaves just its own contribution. Testing all groups shows each contribution already lies in $K'$. If $K'=0$ the groups thus give at most six normals. For $\dim K'=1$ with no normal in $K'$ there are at most five groups of size at most two. With a normal in $K'$, any pair outside it has independent images in the quotient by independence of three original normals, again giving at most six normals. This contradicts $M\ge11$ in every case. The separate incidence argument supplies this lower bound.

## A decomposition when each tag group is removable

Say that a tag group is removable if the normals outside the group span $V^*$. Assume every tag group is removable. For each determined tag line $L$ choose a nonzero functional $\lambda_L$ on $S$ vanishing on that line. Then there is a unique decomposition

$$
 T(s)=\sum_L\lambda_L(s)\,C_L,\qquad C_L\in\operatorname{Sym}^4 A_L .
$$

In particular, only lines whose deletion lowers normal rank can contribute.

Here are details of the descent to $V$. For each tag $p$ take an abstract coordinate space $W_p$ with basis indexed by its normals. On $W=\bigoplus_p W_p$ let $\pi:W\to V^*$ map the basis vectors to those normals. Put $R=\ker\pi$. Removability says the projection of $R$ to each $W_p$ is surjective. Pull back $T$ to an $S^*$-valued quartic on $W$. By the triple identity its monomials involving at least two groups are supported on unique lines. For each line $L$ their sum is $\lambda_L Q_L$, where $Q_L$ is a scalar quartic on the groups of $L$. Indeed their coefficients vanish on the two distinct tags appearing in the monomial.

For $r\in R$, the derivative of the full pullback along $r$ vanishes. Its mixed cubic monomials can come from only one line each. Thus

$$
 \partial_r Q_L=\sum_{p\in L} B_p(r)
$$

where each $B_p(r)$ is a homogeneous cubic solely on $W_p$. Mixed derivatives commute. For $r,r'\in R$, comparison of pure quadratics gives

$$
 \partial_{r'_p} B_p(r)=\partial_{r_p} B_p(r').
$$

If $r_p=0$ then $B_p(r)=0$ by surjectivity onto $W_p$. Hence $B_p$ factors as a linear function of $r_p$. It is the gradient of a quartic $D_p$ on $W_p$, since the displayed symmetry gives the integrability condition. Explicitly take $D_p(x)=B_p(x)(x)/4$ after that factorization, using Euler's homogeneous identity. Subtracting the $D_p$ from $Q_L$ gives a quartic with all $R$-derivatives zero. It descends to $V^*$ and is killed by all normals outside $L$, giving $C_L$ as claimed. The difference after subtracting all line terms is a sum of pure quartics with all $R$-derivatives zero. Surjectivity kills each pure term separately. The same reasoning gives uniqueness, as the mixed parts fix each line term up to a descending sum of pure terms.

## Consequences in the removable case

**No three distinct tags collinear.** If there is no low tensor and no three distinct tags collinear, the decomposition is supported on pairs of tags. Each $A_{pq}$ projects injectively to each of the two normal coordinate groups, since a vector supported on one group is zero. If in addition no tag is repeated, every $A_{pq}$ is at most one-dimensional and

$$
 M\le10,\qquad \text{with }M\le8\text{ if }K=0.
$$

To see the count, join two groups by an edge when their line tensor is nonzero. Each edge supplies a vector with exactly its two endpoints as support. For every nontrivial connected component the vectors on a spanning tree are independent, giving rank at least its size minus one.

Let $k=\dim K$. Each nonzero edge is a fourth power times a nonzero scalar, since both groups are singletons. Let $W_0$ be the span of the edge vectors in $V$. It equals $K^\perp$. In fact annihilating $T$ forces annihilation of each edge vector by further contracting the two forms at its endpoints, which isolates that edge. Thus the component ranks sum to $6-k$. For $k=0$, every component of size at most three has full rank, since a dependence of the projected normal coordinates on the edge span would be a dependence of at most three original normals. There are at most two components of size at least four, each costing at least three ranks. Thus $M\le8$ in this case.

For $k=1$, an isolated vertex has its normal in $K$ and there can be at most one. In its presence every other component has size at least three, since the two projected normals of a two-vertex component are proportional modulo $K$, making a dependent triple with the isolated normal. Thus $M\le 1+5+2=8$ in this case. Without an isolated vertex, every component costs at least one rank, giving $M\le5+5=10$. If $M=10$ the graph is five disjoint edges. If $M=9$ it consists of three disjoint edges and a three-vertex component of rank two. This last component is a triangle. A path would lose both of its edge terms on evaluation at the middle tag, leaving rank at most three, contrary to the assumption of no low tensor. For $k\ge2$ we already obtained $M\le6$.

**Allow repeated tags, still with no three distinct tags collinear and all tensors high.** In the removable case we have $M\le12$ for $K=0$ and $M\le14$ for $\dim K=1$.

First take $K=0$. The spaces $A_{pq}$ of contributing lines span $V$, since otherwise a common annihilator would kill the whole lift. Choose a basis of six vectors from these spaces, each supported on just its two tag groups. Count each vector as an edge, allowing multiplicity. The degree of a group is at least its number of normals because their restrictions to the basis are independent and are zero outside its incident edges. There are twelve incidences in total.

At equality, each group's matrix on its incident coordinates is square and invertible. Thus any vector supported on a pair of groups belongs to the span of the basis edges joining that pair, by checking all other groups. A degree-one group $p$ with neighbor $q$ has its sole normal killing $T(s_q)$, since no other term of the decomposition contributes to its contraction. The neighbor cannot have two normals, since then $K_q$ has dimension at least three. If the neighbor has just one, the two normals are proportional, again impossible. Hence every group has degree two and contains two faces. A double edge would again make a normal at one end kill the tensor at the other, impossible. Therefore the graph consists of a six-cycle or two triangles, with a pure fourth power on each edge. Each normal has nonzero evaluations on both incident edges, since otherwise it would kill the tensor at the other end of its only visible edge. The two corresponding line functionals are independent, so every normal gives a contraction of rank two on $S$ and its face has a unique private site.

Now take $\dim K=1$. Every tag group's normals have rank at most one on $K^\perp$, since together with $K$ they annihilate that tag's high tensor. All line tensors belong to $\operatorname{Sym}^4 K^\perp$. To see this, contract the decomposition by a member of $K$ and pull back to $W$ as before. The mixed cubic monomials are unique to their lines, so each contracted term has only pure cubics. Such a descending sum of pure cubics is zero by removability. The intersection $A_{pq}\cap K^\perp$ has dimension at most one because it injects into a single group's coordinates. Thus the contributing lines again give edge vectors, now spanning $K^\perp$ of dimension five. As before the connected component ranks add and each connected component with $t$ groups contributes at least $t-1$ ranks.

If a normal belongs to $K$, every group has at most one normal outside $K$, and no two of those are proportional on $K^\perp$. Therefore every nontrivial component has at least three groups, and there are at most two such components. Every normal outside $K$ occurs in one, yielding $M\le 1+5+2=8$. If no normal lies in $K$, there are no isolated groups. Each component of rank one has exactly two groups and at most two normals altogether by independence of every three original normals. Each component of rank $r\ge2$ has at most $2(r+1)$ normals. Summing over ranks totaling five gives $M\le 2\cdot5+2\cdot2=14$.

**A low tensor is present.** Assume $d\ge6$ and every tag group is removable. Then $M\le11$. If $M\ge8$, there are exactly six distinct tags. Apart from the low tag $i$, every face has exactly one private site, and the five other tags lie on a line.

Indeed all tags other than $i$ lie on one line $L$ by the proposition. The low tag does not belong to $L$. Every other tensor is high, since its tag lies on a line with two others. The decomposition on the plane in $S$ corresponding to $L$ uses only the lines from $i$ to the other tags $j$. Each space $A_{ij}$ is at most one-dimensional by projecting to the singleton group at $i$, using removability of $j$. Call $j$ active if this line contributes, and write $v_j$ for a generator of the corresponding space. The active $v_j$ are independent because each is nonzero on its own group and zero on every other group except $i$. Their number $r$ is at most six. For an active $j$, $T(s_j)$ uses the other $r-1$ terms, so $r\ge5$ by high rank. There is an active tag since the lift is injective on the plane.

Let $W_0$ be the span of these $r$ vectors. On $W_0$ each normal outside $i$ either vanishes or is supported on just the coordinate of its own active group. For $r=6$ this forces all groups to be active singletons and $M=7$. For $r=5$ at most one normal vanishes on $W_0$. If one does, no two remaining normals can be proportional on $W_0$, since this would give a dependent triple. Then $M\le7$ again. Otherwise there are five active groups of size at most two, giving $M\le11$.

In the latter case each normal $f_j$ outside $i$ has $f_j T$ of rank two. On the plane of $L$ its image is the nonzero line generated by $v_j^3$. At $s_i$ the value cannot belong to that line because contracting further with any normal from a different group other than $i$ gives a nonzero tensor by the low-tensor argument. Thus the kernel of $f_j T$ is one-dimensional. Two distinct private sites of that face would have independent classes by one-face localization and quartic interpolation, both in this kernel. Hence there is only one.

The low face also has a unique private site. In fact $f_i T$ on $S$ has rank two. The term of $L$ is killed by $f_i$. The other terms give the independent cubes $v_j^3$ with nonzero scalar factors $f_i(v_j)$ times the line functionals for the distinct lines through $i$. At least two line functionals are independent. Thus the [unique-private-site bound](twelve.md) excludes this entire low case when $d\ge6$ and all groups are removable.

## What survives the parity inequalities

The remaining claims in this section assume full normal span, removability of every tag group, and no three distinct tags collinear. Use the [eleven- and twelve-face exclusion](eleven.md) and the [thirteen- and fourteen-face exclusion for unique private sites](thirteen.md) as written mathematical inputs. Thus $M\ge13$, and if all private sites are unique then $M\ge15$.

The preceding estimates exclude $K=0$ and $\dim K\ge2$. For $\dim K=1$, no original normal can lie in $K$ by the eight-face bound. We refine the graph description in this final case. Each tag projects to one normal direction on $K^\perp$. An edge vector is nonzero on every normal of either endpoint, since the restricted normals within one tag group are nonzero and proportional. Every component of rank one consists of two singletons. A leaf cannot occur in a larger component. Indeed if $p$ has only neighbor $q$, then each normal at $p$ kills $T(s_q)$. Since $K_q$ has dimension two and contains $K$, these normals are proportional to the normals at $q$ modulo $K$. They are therefore nonzero on all the same edge vectors, so $q$ has only neighbor $p$ as well.

Every group of degree at least two gives only faces with a unique private site. For a normal at this group, contraction of $T$ gives independent cubes of its incident edge vectors, weighted by nonzero scalars and the corresponding line functionals. Independence follows by looking at the other endpoints separately. The line functionals span dimension two, so the kernel in $S$ is one-dimensional.

A rank-$r$ component with $r\ge2$ has at most $r+1$ groups and $2r+2$ faces, whereas a rank-one component has two faces. Ranks add to five. To reach thirteen faces requires two components of rank at least two, and each must have the maximum number of groups. If their ranks are two and three, all groups have degree at least two. Thus every face has one private site, contradicting $M\le14$.

**The only remaining graph is two triangles and an isolated edge.** The ranks are $2,2,1$. There are thirteen or fourteen faces. At thirteen, five triangle groups are doubled and one is a singleton. At fourteen all six triangle groups are doubled. The two endpoints of the isolated edge are singletons with rank-one contraction and the same two-dimensional kernel in $S$. Only those endpoints can have two private sites, and at least one must. No face can have three, by one-face interpolation and the absence of a normal in $K$.

The edge vectors together span $K^\perp$ of dimension five. In each component its normal directions, restricted to that component's edge span, have a unique linear dependence up to scale, since the component has one more group than its rank. Every coefficient in this dependence is nonzero. Indeed evaluation at the edge vectors propagates a zero coefficient along all edges of the connected component. Rescaling the normal directions therefore identifies the edge span with the coordinate hyperplane $\sum_p x_p=0$ in the component's group coordinates. Each edge vector then becomes proportional to a coordinate difference.

## Choosing the lift and excluding pair sites in the remaining graphs

Call the two faces in one group twins. An exact pair site has exactly the two indicated carriers. The remaining graph has the following additional properties.

1. An active edge vector is never proportional to an original vertex.
2. A pair of twins has no exact pair site.
3. Between any prescribed two faces of neighboring groups there is at most one exact pair site. If either face has two private sites there is none.

**Changing the lift.** Put $W_0=K^\perp$. Write the edge terms as $\lambda_{pq}(s) c_{pq}v_{pq}^4$ with nonzero constants and $\lambda_{pq}$ vanishing on the line of the two tags. Remove all terms with $v_{pq}$ proportional to original vertices. This leaves the quotient map unchanged. For any private class of a face at $p$ or $q$, that term was already zero, since contracting by the corresponding normal gives independent incident edge cubes and all the normal evaluations on them are nonzero. Every other group's faces contain that original vertex. Thus all private lifting properties persist. The common annihilator still contains $K$ and has dimension at most one by the preceding bounds, so it is unchanged. Apply the same graph classification to this lift. This proves property 1 and we now use this graph throughout.

**Vertices missing few groups.** Say a vertex $x$ misses a group if at least one face of that group omits $x$. Every vertex outside $W_0$ misses at least three groups. Otherwise choose a nonzero $\lambda\in S^*$ vanishing on the at most two missed tags, and replace the lift by

$$
 T'(s)=T(s)+\lambda(s)x^4.
$$

This remains a section with the required lifted expressions at all chosen interior markers. Its common annihilator is zero. Indeed all contractions of the old lift belong to $\operatorname{Sym}^3 W_0$, whereas $x^3$ does not. A form killing the new lift must thus belong to $K$ and vanish on $x$, which forces it to be zero. The bound $M\le12$ for zero common annihilator now gives a contradiction. For clarity, this last bound uses only the chosen marker expressions, so no preservation of other private lifts is needed for this auxiliary variation. Low tensors for the modified lift are impossible by the low-tag proposition and removability since $d\ge7$ and no three distinct tags are collinear.

Within $W_0$ a vertex missing at most two groups has nonzero coordinates only in those groups. By the component sum equations it misses exactly two groups $p,q$ in the same component and is proportional to their coordinate difference. By property 1 this is an inactive pair of groups. In particular any vertex missing at most two groups is of this type.

**The pair-site argument.** Let $r$ be an exact pair site on $F,G$. Express $T([e_4(r)])-e_4(r)$ in the independent vertex rows. Any vertex $x$ outside $F\cup G$ that misses at least three groups has coefficient zero. Indeed choose the class of $F$ and two further private marker classes on faces omitting $x$, all three tags distinct. Express the class of $r$ in this basis and apply four-face localization to the resulting dependence. There are at most four carriers in total and quartic rank is full. The three basis lifts introduce no coefficient at $x$.

If $F,G$ belong to neighboring groups, no vertex outside both can miss just those groups, by the preceding paragraph. Thus $f_F f_G T([e_4(r)])=0$. The contraction is a nonzero multiple of the edge square times its line functional. The class of $r$ belongs to the corresponding parameter plane.

For twins at $p$ the possible exceptional coefficients outside the union are supported on inactive differences incident to $p$. Contract by $f_F f_G$. The left side from the lift is a sum of squares of active differences incident to $p$, weighted by the incident line functionals with nonzero scalar multipliers. The other side is a combination of squares of inactive differences incident to $p$. All these squares are independent, since the differences from a fixed vertex to the others in its component are independent. Hence every incident line functional vanishes on the class of $r$. The degree at $p$ is at least two because rank-one components have no repeated tag. Thus the class of $r$ belongs to the single tag of $F$.

Finally, any collection of up to three sites in $F$, each private there or shared by precisely $F,G$, has independent classes. If there is a shared site, localize a dependence to the two faces and multiply by $f_F$. The resulting cubic relation on $U_G$ misses the nonempty intersection with $F$, so all coefficients outside $F$ vanish. Now use quartic interpolation on $F$ with the chosen sites. With no shared site, one-face localization suffices. This proves property 2 using the private marker of $F$, and property 3 using that marker and two prospective pair sites. If $F$ has two private sites, its normal contraction has rank one and its group is an endpoint of an isolated edge. Both private classes lie in the incident parameter plane. One pair site would already violate independence of three classes there.

## Additional restrictions on the twelve-face equality graph before applying parity

The parity inequalities already exclude the following case. The proof records a separate use of the lift for shared sites.

Suppose all tensors are high, all tag groups are removable, no three distinct tags are collinear, $K=0$, and $M=12$. Refer to the two faces in one tag group as twins. Write $w_e$ for the six basis vectors indexed by the graph edges. Each tag $p$ has two incident edges and two normals, with a nonsingular two-by-two evaluation matrix and all four entries nonzero. The lift at that tag is a sum with nonzero coefficients of $w_e^4$ over the other four edges.

**No vertex of $X$ is proportional to any $w_e$.** Suppose otherwise and take a face $F$ at a tag $p$ not incident to $e$. The vertex in question belongs to $F$. All four basis vectors occurring in $T(s_F)$ are killed by the two twin normals while $q_F$ is not killed by the other twin normal. Thus $q_F$ and the four vectors are linearly independent in the five-dimensional homogenized supporting hyperplane. Contracting the lifted expression by the other twin's normal expresses the cubic at $q_F$ on $U_F$. Hence $F$ has dimension four and the cubic rows on $U_F$ are independent by the interior separation lemma.

Equate the two expressions for $T(s_F)$, absorbing every power of a vector proportional to an original vertex into its coefficient. Besides original vertices this leaves $q_F$ and at most three more vectors, a linearly independent family. Multiply the relation by any form vanishing on this family. Cubic independence on $U_F$ implies that every original vertex remaining with nonzero coefficient lies in its linear span, of dimension at most four. In this span a cubic separates $q_F$ from those original vertices. Indeed project the vertex vectors modulo $q_F$. Any subspace of dimension $j=1,2,3$ in the quotient has at most $2,4,9$ such projected vectors respectively by the flat caps on the preimage, counting multiplicities. The Rado–Horn theorem supplies three independent families and therefore a cubic separator. Multiplication by a linear selector for $q_F$ on the independent family of added vectors gives a quartic contradiction. This proof allows edge vectors at infinity.

It follows that every vertex misses faces in at least three distinct tag groups. Its expansion has at least two nonzero edge coordinates, whose endpoints include at least three groups. At each such group at least one of the two normals is nonzero by invertibility.

**No nonvertex site has precisely a pair of twins as carriers. At most one site has precisely a prescribed pair of faces from neighboring groups as carriers.** In fact let $r$ have exactly two carriers $F,G$. For any vertex $x$ outside both faces, take the private classes of $F$ and two other faces missing $x$ in two further distinct tag groups. These form a basis. Express the class of $r$ in this basis. Four-face localization applies since the carrier union has size at most four and the quartic evaluation rank is full. The basis lifts have zero coefficient at $x$ outside their own marker rows. Therefore $T([e_4(r)])-e_4(r)$ has zero coefficient at $x$ in the independent rows of $X$. Varying $x$ shows that only vertices of $F\cup G$ enter. In particular

$$
 f_F f_G T([e_4(r)])=0.
$$

For twins the kernel of this mixed contraction on $S$ is their common tag, since the contraction is the sum of two independent edge squares with nonzero coefficients multiplying the two distinct incident line functionals. For neighboring groups its kernel is the parameter plane of their common edge. On the other hand the classes of $q_F$ and any one or two such shared sites are independent. Indeed localize a dependence to $F,G$, then contract by $f_F$ to get a cubic relation on $U_G$ missing the nonempty intersection with $F$. This forces all coefficients outside $F$ to vanish by full support or interpolation. Quartic interpolation on $U_F$ with at most three added sites finishes. The claimed bounds follow by comparing dimensions.

Finally, if a site belongs to both twins at a group and one face at a neighboring group, it belongs to both twins at that neighbor. The two vanishing edge coordinates force one coordinate at the neighbor to vanish. Its remaining coordinate must vanish too, because every matrix entry is nonzero.

## Removing the group deletion hypothesis in codimension one

The following argument is independent of the line decomposition. It also finishes the preceding two-triangle case using the [hexagon count](hex.md). Retain full normal span and no collinear triple of distinct tags. Use the bound $M\ge13$ from the [general parity inequality](eleven.md). Thus $d\ge7$, and the low-tag proposition excludes low tensors even without removability. Indeed, among the other at least six tags it would put at least four on a line.

For $v\in V$ define its group support by the tags at which at least one normal is nonzero on $v$. Put

$$
 W=\operatorname{span}\{v\in V:\text{the group support of }v\text{ has size at most two}\}.
$$

**Claim.** This $W$ has codimension at least two. In particular every case in which all groups are removable is excluded under the hypotheses of this section.

Choose a basis of $W$ from the indicated vectors. If $W=V$, the sum of the dimensions of the normal groups would be at most twelve by counting support incidences of these six basis vectors, impossible. Suppose then $\dim W=5$. The sum of group ranks on $W$ is at most ten. The drop from the original sum $M\ge13$ costs at least three groups, since restriction to $W$ can lower each rank by at most one. In each such group the span of its normals contains $W^\perp$. Hence $W^\perp$ kills the tensors at three distinct tags and therefore on all of $S$. Since $\dim K\le1$ this gives $K=W^\perp$.

The projected normals, meaning their restrictions to $W$, have rank at most one per group. Otherwise $K_i$ would contain the two normals and $K$ independently, contradicting high rank. Take one coordinate per nonzero group to identify $W$ with a subspace of a coordinate space. We give details of its decomposition because this step allows nonremovable groups.

* Split off every coordinate axis contained in the subspace as a one-dimensional block. On the remaining coordinates connect two indices if some vector of the subspace has exactly those two coordinates nonzero. The subspace is the direct sum of its pieces on the connected components, since it was generated by vectors on at most two coordinates.
* A remaining component on $t$ indices has dimension $t-1$. A spanning tree gives $t-1$ independent vectors by leaf elimination, and a full $t$ dimensions would give a coordinate axis. The one relation among component coordinates has no zero coefficients, by applying it to the vectors on the tree edges. After rescaling coordinates, the component is the sum-zero hyperplane. In particular any two of its coordinates support a difference vector.
* A rank-one block, whether a single axis or a two-index component, accounts for at most two original faces, since three original normals cannot be proportional modulo $K$. A rank-$r$ block with $r\ge2$ accounts for at most $2(r+1)$ faces. If a normal lies in $K$, there can be only one such normal, no two others may be proportional modulo $K$, and hence the other normals number at most $5+2=7$ by the block count. This contradicts $M\ge13$.

Here is the private-site test on these blocks. For a normal $f$ in a block of rank at least two the contraction $fT$ has rank two. Indeed the other groups still span $W^*$ after deleting that group by the sum-zero description. A nonzero cubic in the image therefore has nonzero contraction by some other normal $g$. If $fT$ had rank one, $gfT$ would have the same kernel. It kills the tag of $g$, so $f$ and $g$ would both annihilate the tensor at that tag. Together with $K$ these are three independent forms, since the two projected directions are distinct. This contradicts high rank. The rank cannot exceed two because $fT$ kills its own tag. Thus every such face has just one private site.

The ranks sum to five. To reach thirteen faces requires two blocks of rank at least two. If the ranks are two and three, all private sites are unique. This contradicts the [unique-site bound of fifteen](thirteen.md), since the block count gives at most fourteen. Hence the ranks are $2,2,1$. Each of the two rank-two blocks consists of three groups. For $M=14$ both account for six faces. For $M=13$ at least one accounts for six. The remaining rank-one block contains one or two faces. Only this block can contain a two-private face and at least one must occur by the unique-site bound. No face has three private sites since there is no normal in $K$.

**The rank-one block.** Let $v$ generate its axis in $W$. Suppose a face in it has two private sites and normal $f$. The contraction $fT$ has rank one since two independent classes are killed. Every normal $g$ from a different block kills $fT$. Otherwise $gfT$ would have the same kernel as $fT$ and the preceding high-rank contradiction applies again. Thus $fT$ is a multiple of $v^3$ since the outside blocks span the complementary dual coordinates. Splitting the direct sum of $W$ into the axis and the other blocks yields

$$
 T(s)=\lambda(s)v^4+T_{\rm rest}(s),\qquad \lambda\ne0,
$$

where the second summand is supported on the other blocks. Indeed contraction by $f$ differentiates only in the axis direction. The vector $v$ cannot be proportional to an original vertex. Otherwise remove that fourth-power term, preserving the section and all chosen marker expressions. For the axis faces the term is zero at their tags and all other faces contain the vertex. This would give a section whose whole image is supported on a space of dimension four. A normal on another block acts nontrivially on that space, yet kills its own marker tensor, leaving support of dimension at most three. The low-tag proposition applies unchanged to this new section and gives a contradiction.

If there are two faces $F,G$ in the rank-one block, an exact pair site on them is impossible. First consider any vertex $x$ outside both. If $x\notin W$ and it misses at most two tag groups, vary the section by $\mu(s)x^4$ with a nonzero $\mu$ killing those tags. The chosen marker expressions persist. For this new section $W^\perp$ must again annihilate the entire image by the same three group rank drops, since $W$ depends only on the normals and the chosen tags. This contradicts $x\notin W$. If $x\in W$, its nonzero axis coordinate forces its group support to have at least three tags. Otherwise its other blocks would be zero by the sum-zero equations, making it proportional to $v$. This works whether the axis represents one tag or two.

Now an exact pair site $r$ on $F,G$ has its lift supported on its own row and vertices of $F\cup G$. For each exterior $x$ use the marker of $F$ and two other missed tags to span $S$ and apply four-face localization, exactly as above. Hence $f_F f_G T([e_4(r)])=0$. Both axis normals are nonzero on $v$, so this class lies in the plane $\ker\lambda$. Both private classes of the two-private face already lie in that plane. This contradicts the two-face independence of these three sites proved above.

The six normals at a full rank-two block span at most three dimensions before projection. Thus they form a convex hexagon after normalization. The [hexagon count](hex.md) applies with the two triangle blocks and the one or two remaining faces. At thirteen faces it needs one full hexagon and total incidence at most $177+7\cdot32=401$, and at fourteen it needs two full hexagons and total incidence at most $2\cdot177+2\cdot32=418$. The other required facts are at most two double carriers and no exact pair site between two double carriers. This excludes both possibilities, proving the claim.

Finally if all groups were removable, the line decomposition would put the entire lift in $\operatorname{Sym}^4 W$ since each contributing line has only two tags. This would give $\dim K\ge2$, impossible. Thus in this full-span, no-three-collinear case, a remaining configuration must have nonremovable groups and $\operatorname{codim}W\ge2$.

The general case with collinear triples and lower normal spans requires separate arguments.
