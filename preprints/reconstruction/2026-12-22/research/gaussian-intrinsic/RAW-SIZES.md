# The raw Gaussian cuts classify complete models by local cardinality

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $D$ be the complete ranked diagram of the seven readings and $D_{\rm fin}$ its raw weighted cuts and finite rational constructions. A complete model here is a faithful realization with literal intersections of all distinguished labels, complete for the metric of least supports. A raw isomorphism is a rational linear bijection carrying each raw cut onto its counterpart. It then does the same for all finite constructions. A raw homomorphism only has to preserve the cuts by inclusion. We impose no continuity condition on these maps.

By the [classification on completed labels](MULTIPLICITY.md), each complete model $V$ has a countable partition of the [chamber](CHAMBER.md) $X$ into measurable parts of homogeneous density $\kappa$. On such a part every positive central restriction has density $\kappa$ in the support metric. Write $\kappa_V(x)$ for the resulting function, using $\aleph_0$ on the separable part, and put
$$
          \lambda_V(x)=\kappa_V(x)^{\aleph_0},\qquad
          \lambda_*(V)=\min\{\lambda:\mu(\lambda_V=\lambda)>0\}.
$$
All cardinal comparisons of functions are almost everywhere. No regularity assumption on these cardinals is needed.

**Classification theorem.** For complete models of arbitrary size,
$$
 \boxed{\quad V\simeq_{\rm cut} W\quad\Longleftrightarrow\quad
                   \lambda_V=\lambda_W\ \text{a.e.}\quad}            \tag{1}
$$
There exists an injective raw homomorphism $V\to W$ exactly when $\lambda_V\le\lambda_W$ almost everywhere. In that case one can choose such a map with a raw left inverse. Both criteria can be read directly from the cardinalities of the unary intersections of raw finite constructions.

**Division ring theorem.** For every division ring $\Delta$ of characteristic zero, with unital actions and $E_{\rm cut}(V)$ the ring of raw endomorphisms,
$$
 \boxed{\quad \Delta\hookrightarrow E_{\rm cut}(V)\quad\Longleftrightarrow\quad
                      |\Delta|\le\lambda_*(V).\quad}               \tag{2}
$$
In particular **exactly the division rings of characteristic zero of size at most continuum** act in every complete model on the raw cuts. Compare [the theorem for all faithful realizations](UNIVERSAL.md) and the [completed-label field theorem](MULTIPLICITY.md).

**Frame actions.** Every complete model admits a genuine action implementing binary frame relabelings on all completed labels. Any two such implementations are conjugate by an automorphism fixing the completed labels. The criteria in (1) and (2) are unchanged if the maps sought must intertwine prescribed genuine frame actions. Section 7 proves this by comparing the two module profiles for a finite crossed product.

The main new step is a construction of $\kappa^{\aleph_0}$ vectors using finite strings over $\kappa$. It lets the [continuum-sized comparison](CUTS.md) run at the full cardinality of any homogeneous part. Section 6 gives the sharp threshold for extending partial raw isomorphisms.

## 1. Restriction and pasting

Write $A$ for the algebra of maps with distinguished graph. We use three facts proved in the preceding notes.

* By the [module theorem](MODULES.md#2-the-metric-and-the-exact-representation-theorem), a completed label is the image of an idempotent matrix over $A$. Every positive central event $z$ therefore splits all labels, in every arity. Write $zV$ for its summand and $zP=P\cap(zV)^s$ for restriction in arity $s$. The restricted model is complete and faithful for the restricted diagram. One may normalize ranks by the mass of $z$.
* By [homogeneous decomposition](MULTIPLICITY.md#1-homogeneous-parts), on a homogeneous part of uncountable density $\kappa$ the model is isomorphic on all labels to $\widehat{(Az)^{(\kappa)}}$, the completed direct sum of $\kappa$ copies of the regular module of $Az$. Every vector has at most countably many nonzero coordinates. In any such completed sum every label is interpreted coordinatewise, by its matrix idempotent.
* By [total factorization](TOTAL.md) labels admit sections in the centered diagram over the real total $H$ with Gaussian distribution $\nu$. A global finite construction $P$ has a version $h\mapsto P(h)$ continuous in rank distance off a finite set, by [the continuity argument](CUTS.md#1-two-ingredients).

Every finite construction on $zV$ is a restriction $zP$ of the same construction globally. All the operations, including existential projections, split across complementary central pieces. A label $L$ supported on $z$ satisfies $L\subseteq zP$ exactly when $L\subseteq P$. This permits the use of the continuity of **global** finite terms even when the restricting event is only measurable.

Every countable measurable central partition gives a full product decomposition of vectors and labels. Indeed the finite pastings of any prescribed components are Cauchy, since the rank of the omitted event bounds the size of a remaining vector, up to the arity for tuples. Projections are continuous and determine the limit uniquely by literal meets. Label membership is closed, hence equivalent to membership on every piece. Thus raw homomorphisms chosen separately on corresponding pieces can be pasted, even if they are discontinuous.

We also use solvability of arbitrary systems of cosets of labels with the finite intersection property. For clarity, select decreasing finite intersections $x_j+P_j$ with $r(P_j)$ tending to the infimum $m$ over all finite intersections. Put $P=\bigwedge_j P_j$. Replace $x_j$ by its projection onto a distinguished complement of $P$ along $P$, using [complementation](COMPLEMENTS.md). The representatives stay in the same cosets and are Cauchy since their tail differences lie in the complement intersected with $P_j$, of rank $r(P_j)-m$. Their limit $x$ solves this sequence. For any other coset $y+Q$, $x-y\in P_j+Q$ for all $j$, and $r(P_j+Q)-r(Q)\le r(P_j)-m$. Its least support therefore lies in $Q$ by strict rank. This proves simultaneous solvability. The same proof works on every restriction.

## 2. Independent vectors at the full local cardinality

Fix a homogeneous event $z$ of density $\kappa$ and put $\lambda=\kappa^{\aleph_0}$. For every nonzero unary distinguished label $L$ supported on $z$, we construct vectors $v_\alpha\in L(zV)$ for $\lambda$ indices such that for any distinct $\alpha_1,\ldots,\alpha_s$ and every global finite construction $P$ in arity $s$,
$$
       (v_{\alpha_1},\ldots,v_{\alpha_s})\in zP
                     \quad\Longrightarrow\quad L^s\subseteq zP.    \tag{3}
$$
The vectors are distinct, as seen by the diagonal test. Every metric space of infinite density $\kappa$ has at most $\kappa^{\aleph_0}$ points, since points are limits of sequences from a dense set. Thus (3) in particular proves
$$
                    |L(zV)|=|zV|=\kappa^{\aleph_0}.                \tag{4}
$$

**A partition of the total axis.** Given any countable list of unary labels $B_j\le L$, there is a countable measurable partition of the total axis into cells $C_n$ such that for every $j$, every coordinate insertion $\iota$ into any finite arity, and every global $P\in D_{\rm fin}$,
$$
       \iota B_j\nsubseteq P\quad\Longrightarrow\quad
               z_{C_n}\iota B_j\nsubseteq P\quad\text{for every }n. \tag{5}
$$
Here $z_C$ is the projection to $H\in C$. To see this take countably many compact sets covering almost all of the axis on which the section $B_j(h)$ is continuous, separately for each $j$. This follows by uniform approximation by finite-valued measurable functions off sets of arbitrarily small measure, then restricting each of their finitely many level sets to compact subsets with summable losses. Intersect the resulting compact sets for the approximating sequence and repeat with total loss tending to zero.

A positive inclusion deficit $r(\iota B_j)-r(\iota B_j\cap P)$ is positive pointwise on a positive-measure set. On one of those compacts it is positive throughout a relatively open subset of positive measure, using continuity away from the finitely many possible discontinuities of $P$. Hence it is positive on one of the countably many positive-measure intersections of our compacts with rational open intervals. Choose each cell of the partition to meet each of these listed sets in positive measure. Indeed the space of measurable sets modulo null sets is complete in the symmetric-difference metric, as a subsequence with summable differences converges almost everywhere. Splitting a prescribed positive set into two positive parts is an open dense condition there by nonatomicity. Baire gives a simultaneous split for the list. Repeat on the remainder, assigning any final unused set to the first cell. This proves (5).

**Uncountable $\kappa$.** Use $zV=\widehat{(Az)^{(\kappa)}}$. Take an idempotent $p\in Az$ with image $L$ and use the partition for the single label $L$. In the regular module the vector $p$ has support exactly $L$, since any idempotent $q$ fixes $p$ precisely when its image contains the image of $p$. Likewise $z_{C_n}p$ has support $z_{C_n}L$.

Use distinct free coordinates for all nonempty finite strings over an alphabet of size $\kappa$. For each infinite branch $\alpha\in\kappa^{\mathbb N}$ set
$$
                v_\alpha=\sum_{n\ge1} e_{\alpha|_n}\,z_{C_n}p,     \tag{6}
$$
where $e_s$ inserts an entry at coordinate $s$. The series converges since the tail is supported on the remaining total cells. Given distinct branches, choose $n$ so their prefixes of length $n$ differ. Testing membership in $zP$ at the coordinate for one such prefix gives the vector $z_{C_n}p$ in the corresponding tuple position and zero elsewhere. Thus $z_{C_n}\iota L\subseteq P$. By (5), $\iota L\subseteq P$, for each tuple position. Adding proves (3).

**The separable case.** Here $\kappa=\aleph_0$ and $\lambda=\mathfrak c=2^{\aleph_0}$. Choose countably many vectors $x_j\in L(zV)$ whose supports $B_j$ have join $L$. Indeed all such supports have join $L$ by faithfulness, and finite subjoins with ranks tending to their supremum suffice. Set $x_0=0$ and use (5). Index the cells by pairs $(k,f)$ for $k\ge1$ and functions from the $k$-bit strings to nonnegative integers. For an infinite binary string $\alpha$, paste $x_{f(\alpha|_k)}$ on each corresponding cell. For finitely many distinct strings, choose $k$ distinguishing them. One can choose $f$ so any one coordinate receives $x_j$ and all others receive zero. Testing on that cell and using (5) gives $\iota B_j\subseteq P$. Joining in $j$ and adding over positions proves (3). This is the [total-axis construction](CUTS.md#2-many-vectors-with-independent-behavior-on-finite-constructions) with the measurable restriction accounted for by (5).

Finally, if a model has countably many homogeneous parts all with the **same** $\lambda$, the same conclusion holds over their union. For each part with nonzero restriction of $L$, use (3) with the same index set of size $\lambda$. Use zero on the other parts and paste. The total cardinality is at most $\lambda^{\aleph_0}=\lambda$ since $\lambda=\kappa^{\aleph_0}$.

## 3. Extension over a region of constant $\lambda$

On a fixed central event $z$, take two complete restricted models with constant and equal $\lambda$. We show that every rational isomorphism between subspaces of cardinality less than $\lambda$ preserving and reflecting all finite memberships on tuples extends to a raw isomorphism. We recall the rank estimate in the [one-vector argument](CUTS.md#3-extending-a-partial-isomorphism-by-one-vector) since it is what permits arbitrary cardinals and all real thresholds simultaneously.

Take one new vector $y$ in the source. In the target prescribe all conditions $(x',w)\in P$ whenever $(x,y)\in P$ for a tuple of old parameters $x$ with mate $x'$ and a finite label $P$ on the restriction. Each finite list is solvable by preservation of the existential projection on its parameters. Section 1 solves all the coset conditions simultaneously, with solution set $w_0+L$ where $L$ is the meet of their vertical directions. The direction in the source is the same label.

For a negative condition $(x,y)\notin P$ write $P_v=\{v:(0,v)\in P\}$. If $L\subseteq P_v$, no target solution can violate this negative condition. Otherwise the positive conditions together with the extra membership would be finitely solvable in the source by reflection of existential projections, hence simultaneously solvable there. The new solution would differ from $y$ by an element of $L$, a contradiction.

If $L=0$ this suffices. Otherwise use the $\lambda$ candidates $w_0+v_\alpha$ from (3). For a fixed parameter tuple $x$ of length $p$, take any finite list of distinct offending indices $\alpha_j$ with respective violated conditions $P_j$, $1\le j\le s$. The finite construction
$$
        \exists a,b\quad (a,b+u_j)\in P_j\quad(1\le j\le s)
$$
contains the tuple $u_j=v_{\alpha_j}$, using $a=x'$ and $b=w_0$. Hence by (3) it contains $L^s$. In the unprojected system restrict $u_j\in L$. The projection to $(u_j)_j$ is full on $L^s$, while the projection to $(a,b)$ has rank at most $p+1$ and kernel of rank $\sum_j r(L\cap(P_j)_v)$. With normalized ranks on the part this gives
$$
                \sum_j\big[r(L)-r(L\cap(P_j)_v)\big]\le p+1.     \tag{7}
$$
All summands are positive. There are at most $m(p+1)$ indices admitting a violation of deficit at least $1/m$. Thus only countably many candidates are lost per tuple, regardless of the number of real thresholds.

Fewer than $\lambda$ parameter tuples each excluding countably many candidates exclude fewer than $\lambda$ candidates. Indeed for any infinite $\theta<\lambda$ the product $\theta\cdot\aleph_0=\theta$ is still smaller, and $\lambda\ge\mathfrak c$. Choose a remaining candidate. Rational preimages ensure the extension to the two spans preserves and reflects all finite memberships. Enumerate the two models in length $\lambda$, extending in alternate directions and taking unions at limits. Below the initial ordinal of $\lambda$ a span generated by the initial subspace and the earlier steps has cardinality less than $\lambda$, even for singular $\lambda$. This proves the extension claim.

## 4. Isomorphisms and injections

If the two profiles in (1) agree, take the countable common refinement of the homogeneous partitions and use Section 3 on each part, starting from zero. Paste the resulting isomorphisms by Section 1.

In particular **a canonical raw representative on a homogeneous part** $z$ is
$$
                      \widehat{(Az)^{(\lambda)}}.                 \tag{8}
$$
Its density on every positive subevent is $\lambda$ by the free-coordinate description. Finite vectors from dense sets give the upper bound, and the free unit vectors separated by the rank of the subevent give the lower bound. Since $\lambda^{\aleph_0}=\lambda$ it has the required raw profile. If $\lambda_V\le\lambda_W$ almost everywhere, use (8) on common parts and include the smaller coordinate set in the larger one. Coordinate projection is a left inverse preserving all labels in these representatives. Transport and paste to get a split raw injection.

Conversely, the [closed-event theorem](BICOMMUTANT.md#3-which-central-events-are-intersections-of-finite-constructions) shows that for every compact $F\subset X$ the unary summand $z_FV$ is the intersection of interpretations of a family of finite constructions determined by $F$. An injective raw homomorphism must therefore carry $z_FV$ injectively into $z_FW$. If $\lambda_V>\lambda_W$ on a positive-measure set, take a positive-measure common homogeneous part witnessing this, then a positive compact subset $F$ of it by inner regularity of the chamber law. By (4), $|z_FV|>|z_FW|$, a contradiction. Applying the two directions to a raw isomorphism proves necessity in (1).

This argument does not assume that the raw map commutes with $z_F$. Inclusion of the image of $z_F$ is enough. In particular the injection test is equivalent to comparing cardinalities for **all unary intersections of finite constructions**, since every raw injection respects each such intersection and the compact-event ones already suffice. Equality of all those cardinalities is the isomorphism test. The raw isomorphism classification thus uses no vector metric as additional observed data.

## 5. Operators and fields

Choose a positive compact set $F$ on a part with $\lambda_V=\lambda_*(V)$. Every raw endomorphism preserves $z_FV$ by Section 4. If $\Delta$ acts, evaluating the operators on a single nonzero vector of $z_FV$ is injective on $\Delta$, since distinct elements have invertible difference. This proves the upper bound in (2), even for an arbitrary family of raw operators with pairwise injective differences.

For the converse consider a homogeneous part with representative (8). Let $U$ be a rational vector space of dimension $\lambda$. Every rational endomorphism of $U$ is given in a basis by a column-finite rational matrix. Apply that same matrix on the algebraic direct sum $(Az)^{(\lambda)}$. These operators are $Az$-linear, hence contractions for the module rank metric by the [module inequality](MODULES.md#2-the-metric-and-the-exact-representation-theorem). They extend uniquely to (8), preserving every completed label there. Addition, products and identity agree by density, and the action is faithful by testing the individual coordinates with entries $z$. Any division ring of size at most $\lambda$ acts on $U$ by taking $\lambda$ copies of its left regular representation over $\mathbb Q$. Transport and paste these actions over all parts. Their graphs need not be distinguished in the original model.

The argument gives more. A single copy of
$$
                  \operatorname{End}_{\mathbb Q}
                       (\mathbb Q^{(\lambda_*(V))})
                         \ \hookrightarrow\ E_{\rm cut}(V)         \tag{9}
$$
works for the whole model. On a larger part repeat the representation on sufficiently many disjoint blocks to fill its coordinate set. Thus a simple nonzero unital rational algebra acts faithfully in $E_{\rm cut}(V)$ if and only if it admits a nonzero unital rational representation of dimension at most $\lambda_*(V)$. Necessity uses restriction to $z_FV$ and simplicity. Sufficiency uses (9) with enough copies of the representation. The bound on families with pairwise injective differences is sharp by using a rational function field of the indicated cardinality.

Since every $\lambda$ is at least $\mathfrak c$, (9) applies in every complete model at dimension $\mathfrak c$. The [regular complete model](MODULES.md#5-the-canonical-regular-realization) has rational dimension $\mathfrak c$. Consequently a unital rational algebra admits a faithful action on the raw cuts in **every complete model** exactly when it admits a faithful rational representation of dimension at most $\mathfrak c$. This last formulation also covers nonsimple algebras.

## 6. The sharp size for extending partial raw isomorphisms

Suppose the profiles of $V,W$ agree as in (1), and put $\theta=\lambda_*(V)$. Every rational isomorphism between subspaces of cardinality less than $\theta$ preserving and reflecting all finite-construction memberships on finite tuples extends to a raw isomorphism $V\to W$. The assertion can fail at cardinality $\theta$ even for $V=W$.

Use the common partition by $\lambda$. On parts with $\lambda=\theta$, retain the entire given models. On a part with $\lambda>\theta$, refine into common homogeneous density parts and use their **completed-label** free descriptions from Section 1. The densities on both sides are strictly greater than $\theta$, since $\theta^{\aleph_0}=\theta$. On each side retain a block of $\theta$ coordinates containing all coordinates used by the specified subspace on that part. This is possible because each vector uses only countably many and there are fewer than $\theta$ prescribed vectors. The remaining coordinates keep the original density on that part.

The retained models, formed by pasting the retained blocks, are faithful complete realizations of the full diagram with constant raw profile $\theta$. Indeed each retained block is faithful on its central part, and its complementary coordinate summand splits every label. Membership on the retained model is exactly membership in the ambient one. Thus the given partial map still matches all finite memberships, even if it mixes different central parts. Apply Section 3 to the retained models. On the complementary coordinate summands the raw profiles agree on their common central region, so Section 4 supplies an isomorphism there. Adding the two maps gives the desired extension.

For sharpness take a positive compact $F$ on a part with raw profile $\theta$. By (4) its summand has cardinality $\theta$. Use (8) on that summand and an injection of its coordinate set into a proper subset to obtain a proper self-embedding preserving and reflecting all finite tests. On $z_FV$ this is a partial isomorphism for the global finite tests by restriction. A raw automorphism of the entire model must carry $z_FV$ onto itself since the summand is an intersection of finite constructions. It cannot extend this partial isomorphism.

**Scope.** The cardinal exponent in (1) and (2) records a change of observations. A raw isomorphism can change the way rank limits are interpreted on vectors. The completed-label classification still uses the unexponentiated densities and, on separable parts, the measurable multiplicity profile. No assertion here identifies a discontinuous raw map with a distinguished graph.

## 7. Requiring actual frame equivariance

There is a further rigidity result. Let $\Gamma=\mathrm{GL}_3(\mathbb F_2)$ with $d=|\Gamma|=168$. A genuine implementation on $V$ means a rational linear action $L_g$ carrying **each completed label** to its prescribed relabeling. These maps are additional data on vectors. We continue to assume completeness with literal meets.

**Equivariance theorem.** Every complete model admits a genuine implementation. On a fixed model any two genuine implementations are conjugate by an automorphism preserving all completed labels individually. Given genuine implementations on two models, the criteria for isomorphism and injection are unchanged if the maps sought must also intertwine the implementations. This holds for both the completed-label criteria and the raw criteria (1) and Section 4. The actions in (2) and (9) can be chosen to commute with the prescribed implementation. The same is true for the completed-label field actions in [the multiplicity theorem](MULTIPLICITY.md).

In particular this assertion concerns a choice of implementing maps on vectors, despite the [impossibility of a nonzero distinguished implementation](INTERTWINERS.md). We give a proof since the latter obstruction is exactly what makes uniqueness possible here.

### The finite crossed product

Let $\alpha_g$ be the rank-preserving automorphism of $A$ induced by relabeling graphs. It fixes $C=Z(A)$ pointwise. In the arithmetic realization the group permutes the relabeling copies. It preserves each full highest-weight summand and commutes with ordinary scalar multiplication. These give all of $C$ by the [highest-weight calculation](WEIGHTS.md) and [coefficient theorem](DEPTH.md). The statement transfers through the action on graph labels. An action implements the group exactly when $L_g a L_g^{-1}=\alpha_g(a)$ for all $a\in A$. The forward implication uses the graphs. The reverse uses the images of idempotent matrices for labels.

Thus a genuine implementation is an extension of the module structure to the ring
$$
 R=A\rtimes_\alpha\Gamma,\qquad
        (a[g])(b[h])=a\alpha_g(b)[gh].
$$
For $s=\sum_h a_h[h]$ use the matrix
$$
        \pi(s)_{g,k}=\alpha_g(a_{g^{-1}k}),\qquad g,k\in\Gamma.     \tag{10}
$$
This is right multiplication on the row of coefficients of an element of $R$, so $\pi$ is an injective ring homomorphism. Its image is exactly the fixed subalgebra of $M_d(A)$ under
$$
        (\beta_u M)_{g,k}=\alpha_u(M_{u^{-1}g,u^{-1}k}),
$$
as follows by recovering all entries from the identity row.

To apply the general module theorems without assuming extra ring results, form an auxiliary ranked diagram. In arity $n$ take the fixed labels in $D_{dn}$ for the action of $u$ relabeling all entries and permuting the $d$ positions in each block by left translation. Use rank divided by $d$. On the arithmetic model this is an actual diagram on the $d$-fold vector power. Rational operations on the $n$ blocks preserve fixed labels, and those labels are closed since the action is isometric. Every invariant label has an invariant complement. Indeed average an old projection onto it over the group, acting on the matrix as above. Every summand maps into the label and restricts to its identity, so the average does too. Its kernel is the required invariant complement. A unary total graph in this diagram is precisely a fixed $d$-by-$d$ matrix graph, hence belongs to (10). The diagram has separable sorts and its graph algebra is $R$ with rank
$$
                      \ell_R(s)=d^{-1}\ell_A(\pi(s)),             \tag{11}
$$
where matrix rank on the right is the unnormalized image rank. The [general module theorem](MODULES.md) and [two-profile theorem](EMBEDDINGS.md) thus apply to $R$.

The center of $R$ is $C$. In fact if $s$ commutes with $A$, then $a_h\alpha_h(b)=ba_h$ for all $b\in A$. Equivalently $a_h b=\alpha_{h^{-1}}(b)a_h$. For a projection onto each raw cut this says $a_h$ carries the cut into its $h^{-1}$ translate. By [the frame obstruction](INTERTWINERS.md#1-statement), $a_h=0$ unless $h=1$. The identity coefficient must be central in $A$, and all of $C$ commutes with the group.

### The two module profiles after restriction of scalars

Let $V$ carry a genuine implementation. Its two module seminorms, defined by the infimum of the ranks of operators fixing a vector, satisfy
$$
                    |v|_R\le |v|_A\le d^2 |v|_R.                  \tag{12}
$$
Indeed $\ell_R(a)=\ell_A(a)$ for $a\in A$ by the diagonal form of $\pi(a)$. If $sv=v$ then $v=\sum_h a_h L_h v$, so $|v|_A\le\sum_h\ell_A(a_h)\le d^2\ell_R(s)$ by the first row of (10). In particular $V$ is separated and complete for $R$.

The $R$-action is faithful. Its kernel is rank closed by the same estimate $|sv|_A\le d^2\ell_R(s)$. By the [closed left ideal lemma](MODULES.md#1-distinguished-matrices-and-left-ideals) the kernel is $Re$ for an idempotent $e$. Since this ideal is two-sided, $eR(1-e)=0$. Regularity gives $(1-e)Re=0$ as well, by applying $w=wtw$ to each element of that corner. Thus $e$ is central and belongs to $A$, whose action is faithful.

For a central projection $z$ let $\kappa_A(V,z)$ be the density of $zV$ and $m_A(V,z)$ the supremum of the sums of the ranks of finitely many cyclic modules $Ap_j$ whose direct sum embeds in $zV$. Use the corresponding conventions over $R$. We claim
$$
       \kappa_R(V,z)=\kappa_A(V,z),\qquad
                 d\,m_R(V,z)=m_A(V,z).                            \tag{13}
$$
The density identity follows from (12). For the second decompose $V$ into a completed sum of cyclic modules $Re_i$ by [cyclic decomposition](MODULES.md#3-cyclic-coordinates-and-arbitrary-prescribed-independent-families). By (10), restriction to $A$ identifies $Re_i$ with the row module $A^{1\times d}\pi(e_i)$.

For any idempotent matrix $q$ this row module $A^{1\times d}q$ splits into finitely many cyclic $Ap_j$ with $\sum_j\ell_A(zp_j)=\ell_A(zq)$ for every central $z$. Indeed project the distinguished column image of $q$ onto its first coordinate and split the kernel inside that image. The image of the first projection is a unary summand and the kernel lies in $d-1$ coordinates. Iteration gives a distinguished isomorphism with the column image of a diagonal matrix of unary idempotents, padding by zeros. Extending both directions by zero on the chosen kernels gives matrices $F,G$ with $FG=q$ and $GF=\operatorname{diag}(p_j)$, restricted on both sides by these projections. Right multiplication by them gives the asserted row isomorphism. Central restriction preserves the isomorphism, proving the rank identity.

Consequently each $Re_i$ contributes $\ell_A(z\pi(e_i))=d\ell_R(ze_i)$ to the sum of the restricted cyclic ranks, using that $\pi(z)$ has constant diagonal $z$. The algebraic sum remains dense after restriction by (12). Summing gives (13) by the [profile sum formula](EMBEDDINGS.md#1-counting-cyclic-summands), also for infinite values. The two-profile theorem now gives identical criteria for $A$-linear and $R$-linear isomorphisms and injections. In particular any two implementations on the same complete model are conjugate by an $A$-linear automorphism.

### Existence and a form convenient for the raw cuts

Given a complete $A$-model $V$, split every nonzero cyclic summand in its completed decomposition into $d$ isomorphic pieces. This follows by applying [divisibility](DIVISIBILITY.md) to the corresponding column image, then using the row correspondence just proved. Keeping one piece of each gives a faithful complete model $U$ with $V\simeq_A U^d$. A finite power commutes with the completion by the two bounds of the product metric, and faithfulness follows since an element killing $U$ kills all $d$ copies.

On $U^\Gamma$ use the $A$-action and group maps
$$
                (av)_g=\alpha_g(a)v_g,\qquad (L_hv)_g=v_{gh}.      \tag{14}
$$
These are compatible with the required group law. The interpretation of a label $P$ in slot $g$ is that of $gP$ on $U$. Each twisted copy has the same two $A$-profiles as $U$, since $\alpha_g$ preserves ranks and fixes every central projection. Equivalently twist the cyclic decomposition, replacing its idempotents by their inverse translates. The [two-profile theorem](EMBEDDINGS.md) identifies that copy with $U$ on completed labels. Hence (14) has underlying completed model isomorphic to $V$. This proves existence. By (13) every prescribed implementation is isomorphic as an $R$-module to this one.

The finite power does not change any of the densities on central events. Thus $U$ and $V$ have the same $\lambda$ profile. Given raw maps between the two base models $U$ constructed by Sections 3–4, use the same map in every slot of (14). It preserves the corresponding raw cuts in every slot because relabeling permutes the cuts. It commutes with the group permutations. This works for inverses and left inverses as well. Similarly the actions in (2) and (9) on $U$ give commuting actions on (14), and the [field criterion on completed labels](MULTIPLICITY.md) applies in exactly the same way to $U$ since the density bounds are unchanged. Transport through the equivariant identifications just proved.

The extra hypothesis in this section is that the prescribed group maps implement the action on the completed labels. The proof makes no assertion about a prescribed system of discontinuous maps known only to permute the raw cuts.
