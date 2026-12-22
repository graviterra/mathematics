# Complete realizations as modules over the algebra of distinguished maps

**Graviterra · Gaussian flags and reconstruction · Written proofs**

Let $D$ be a realized complete strict ranked diagram with its rational operations in all finite arities. Write $W$ for the unary object, $r(W)=1$. Throughout assume **every distinguished subspace in every finite arity has a distinguished complement**. The [complement theorem](COMPLEMENTS.md) proves this hypothesis for the seven readings. No assumption of simplicity or central decomposition is needed here.

Let $A$ denote the rational algebra of total maps $W\to W$ whose graphs are distinguished, with multiplication given by composition. For a distinguished matrix $T$ set $\ell(T)=r(\operatorname{im}T)$, using the given additive normalization on finite powers. Write $E_D(V)$ for the rational endomorphisms of a realization $V$ that preserve every distinguished predicate in every finite arity by inclusion. We call a realization **complete** here when it has literal intersections of arbitrary families of labels and is complete for the least-support metric. This is the notion of [vector completeness with least supports](COMPLETE.md), distinct from completeness of the ranked label spaces.

The conclusions are as follows.

* Faithful complete realizations are precisely the faithful separated complete left $A$-modules for the rank metric below. The endomorphisms in $E_D(V)$ are exactly the $A$-linear maps.
* Every independent family of nonzero cyclic submodules extends to one whose algebraic sum is dense. The completion of that direct sum has explicit coordinates. Each cyclic submodule is already closed and isometric to $Ae$ for an idempotent $e$.
* The left regular module $A$ itself is a canonical complete realization, including genuine relabeling actions if desired. It has $E_D(A)=A^{\rm op}$. When $D_2$ is separable, every division subring with the same unit in this endomorphism algebra is countable.
* Under [divisibility of distinguished summands](DIVISIBILITY.md), every complete realization admits a unital action in $E_D$ of the rank completion of the rational matrix algebras. This includes every countable field of characteristic zero. Thus **exactly the countable fields of characteristic zero** act in $E_D$ in every faithful complete realization of the seven readings, subject to the stated complement theorem. Each field is considered separately.

The [classification by multiplicity](EMBEDDINGS.md) determines the exact field-size bound in each individual realization. The [generic extension criterion](LARGE.md) characterizes realizations carrying the mixed rank law.

## 1. Distinguished matrices and left ideals

A map $W^m\to W^n$ has distinguished graph precisely when its entries belong to $A$. Indeed one can restrict the graph to a coordinate axis and project it to each output coordinate, and one can build the original map from those entries by addition. A distinguished subspace $P\le W^m$ is the image of an idempotent $p\in M_m(A)$. Its graph is given by $y\in P$ and $x-y$ in a chosen distinguished complement. Conversely every such image is a label.

Every rectangular matrix $T$ over $A$ has an inner inverse $S$ with $TST=T$. Invert $T$ on a complement to its kernel, with codomain its image, and extend the inverse by zero on a complement to that image. These operations have distinguished graphs. In particular $A$ is von Neumann regular. A further consequence used repeatedly is
$$
 \ker T\subseteq\ker H
 \quad\Longrightarrow\quad H=HST
 \tag{1}
$$
for matrices with the same domain, since $(1-ST)$ has image in $\ker T$.

The distance $\ell(a-b)$ makes $A$ a complete metric ring. The rank distance of its two graphs is $2\ell(a-b)$ by rank-nullity. A limit of such graphs is still a graph, since its first projection is full and vertical kernel zero by continuity. The inequalities
$$
  \ell(a+b)\le\ell(a)+\ell(b),\qquad
  \ell(ab)\le\min(\ell(a),\ell(b))
$$
give continuity of the ring operations.

**Left ideal lemma.** Given a left ideal $J\subseteq A$, put $K=\bigwedge_{a\in J}\ker a$ and choose a projection $p$ with kernel $K$. Then
$$
             \overline J=Ap=\{b:K\subseteq\ker b\}.
 \tag{2}
$$
The last equality follows from $b=bp$ for any $b$ killing $K$, and this ideal is closed since it is given by $b(1-p)=0$. To prove density let $K_F$ be the intersection for a finite list $F$ in $J$. A projection with kernel $K_F$ belongs to $J$ by (1) applied to the column with entries from $F$. The projection can be chosen as follows. Split $K_F=K\oplus(K_F\cap\operatorname{im}p)$, and in $\operatorname{im}p$ choose a distinguished complement to the second summand. Relative complements are obtained by intersecting an ambient complement with the larger subspace. Let $p_F$ project onto this last complement along $K_F$. Then $\ell(p-p_F)=r(K_F)-r(K)$. These differences tend to zero over suitable finite lists. Indeed take cumulative finite intersections tending to the infimum of finite intersection ranks. The limit is contained in each kernel by adding it to the intersections and using strict rank. This proves (2).

## 2. The metric and the exact representation theorem

For a unital left $A$-module $V$ use
$$
            |x|=\inf\{\ell(a):a\in A,\ ax=x\}.
 \tag{3}
$$
This equals the infimum over idempotents $e$ fixing $x$, since projection onto $\operatorname{im}a$ suffices whenever $ax=x$. It is a seminorm for the additive group. A projection onto the join of two supporting images fixes the sum, proving the triangle inequality. Also
$$
                   |a x|\le\min(\ell(a),|x|).
 \tag{4}
$$
Indeed a projection onto $\operatorname{im}(ae)$ fixes $ax$ whenever $e$ fixes $x$. Every $A$-linear map is contractive by (3). Inclusions of submodules preserve the seminorm exactly, as the test $ax=x$ is unchanged. Every injective $A$-linear map is therefore isometric, and any $A$-linear isomorphism on dense submodules of separated modules extends to an isometric isomorphism of their completions.

Interpret each $P\in D_m$ by $P(V)=pV^m$ for a projection onto $P$. Two choices $p,q$ satisfy $pq=q$ and $qp=p$, hence agree on their images in every module. All the distinguished matrix kernels and images are computed correctly. Namely $\ker T=(1-ST)V^m$ and $\operatorname{im}T=TSV^n$ in the appropriate powers. Thus sums, intersections, rational matrix images and inverse images are computed correctly by the same formulas as on $W$. For example $pV^m\cap qV^m$ is the kernel of the column with entries $1-p,1-q$. If $V$ is faithful, these interpretations reflect inclusions by the test $(1-q)p=0$. Conversely a faithful realization acts faithfully as an $A$-module, since distinct graph labels give distinct maps. In an existing realization $pV^m$ is the original interpretation of $P$ by the image identity.

A tuple $x\in V^m$ admits the seminorm
$$
           |x|_m=\inf\{r(P):x\in P(V),\ P\in D_m\}.
$$
It lies between the maximum and the sum of the individual seminorms, by projection to coordinates and by direct product. Suppose (3) is separated, meaning that $|x|=0$ implies $x=0$. Then the interpretation has literal arbitrary intersections. Let $P$ be the meet of a family $P_i$, take finite intersections $Q_j\supseteq P$ with ranks tending to $r(P)$ and let $p$ be a projection onto $P$. For $x$ belonging to every $P_i(V)$, the tuple $(1-p)x$ belongs to the interpretation of $(1-p)Q_j$, of rank $r(Q_j)-r(P)$. Separation forces $(1-p)x=0$, proving the assertion. Thus $|x|_m=r(\sigma(x))$ for the least label $\sigma(x)$ containing $x$. Conversely literal intersections yield least supports and separation by strictness.

The action passes to the metric completion by (4), and (3) there still gives the completed metric. Indeed (4) by continuity bounds the completed size of any vector fixed by $a$ by $\ell(a)$. For the reverse inequality approximate a completion vector by $x_n$ from the original space with $\sum_n |x_{n+1}-x_n|<\epsilon$ and the first approximation within $\epsilon$. A projection onto the join of the support of $x_1$ and the supports of all differences fixes the limit and has rank at most its completed size plus $2\epsilon$. Thus completion of any separated faithful module again realizes all the labels faithfully.

Finally a rational map between realizations preserving all corresponding predicates by inclusion commutes with every $a\in A$, by preservation of its graph. Conversely every $A$-linear map preserves $pV^m$ coordinatewise for each $p$. In particular
$$
                E_D(V)=\operatorname{End}_A(V).
 \tag{5}
$$
Every $A$-linear isomorphism carries each completed predicate onto its namesake. In particular it is an isomorphism for all raw inputs and their finite rational constructions. No intertwining of separately chosen implementing group maps is implicit here.

## 3. Cyclic coordinates and arbitrary prescribed independent families

For a vector $x$ in a separated module, the left ideal $\{a:ax=0\}$ is closed by (4). By (2) write it as $A(1-e)$ for an idempotent $e$. The map
$$
                 Ae\longrightarrow Ax,\qquad b\longmapsto bx
 \tag{6}
$$
is an isomorphism since $ex=x$ and $Ae\cap A(1-e)=0$. In the left module $A$, the seminorm of $b$ is exactly $\ell(b)$ by (3), using a projection onto $\operatorname{im} b$. Thus (6) is isometric, $Ae=\{b:be=b\}$ is complete, and $Ax$ is already closed. In particular prescribing a cyclic submodule does not require a separate closure operation.

For a closed submodule $U$ and $x\notin U$, the ideal $J_x=\{a:ax\in U\}$ is closed, say $J_x=Af$. Put $y=(1-f)x$. Then
$$
                   y\ne0,\qquad Ay\cap U=0,\qquad x\in U+Ay .
 \tag{7}
$$
Indeed $fx\in U$ and $ay\in U$ implies $a(1-f)\in Af\cap A(1-f)=0$.

Start with **any** family of nonzero cyclic submodules whose algebraic sum is direct. Extend it to a maximal such family by the union-of-chains argument. The closure of the sum must be $V$, since otherwise (7) adds another independent cyclic submodule. When $V$ is complete this proves
$$
               V \simeq \widehat{\bigoplus}_{i\in I} Ae_i .
 \tag{8}
$$
The hat means completion in (3). Here independence means that every finite sum is direct. No inner product is used, and the metric need not be the sum of component distances.

More explicitly the finite vector $(b_i)$ has size
$$
          |(b_i)|=\ell[\,b_i\,]_{i\in I}
             = r\left(\bigvee_{i\in I}\operatorname{im} b_i\right),
 \tag{9}
$$
where the matrix is a single row with its finitely many nonzero entries. An operator fixes this vector exactly when it is the identity on all those images. Formula (8) consists of all families $b_i\in Ae_i$ satisfying
$$
  \inf_{F\subset I\ {\rm finite}}
                   r\left(\bigvee_{i\notin F}\operatorname{im} b_i\right)=0 .
 \tag{10}
$$
Such families have at most countably many nonzero coordinates and are limits of finite truncations. Conversely a Cauchy sequence has limits in each coordinate, and every finite row outside a suitable fixed finite set has rank arbitrarily small, by comparison with one finite truncation approximating the sequence. The supremum over finite rows gives the same bound on the join. This proves (10) and uniqueness, and (9) continues to hold with arbitrary joins. Every coordinate restriction, including restriction to a whole subset of $I$, is contractive.

In particular if $V$ contains $\kappa$ independent free cyclic submodules and has cardinality at most the infinite cardinal $\kappa$, then
$$
                        V\simeq\widehat{A^{(\kappa)}} .
 \tag{11}
$$
Indeed a maximal extension adds at most $\kappa$ terms. Each extra $Ae$ is absorbed by countably many free summands, using $A=Ae\oplus A(1-e)$ and shifting the $Ae$ coordinates by one. Allocate disjoint countable groups of free summands to all extra terms, possible since $\kappa\cdot\aleph_0=\kappa$. These algebraic isomorphisms are isometric by (3) and extend to the completions. The same proof works when only the density character is at most $\kappa$. For each positive integer $n$ the chosen cyclic generators of size at least $1/n$ form a $1/n$-separated set by (9). Their countable union has cardinality at most $\kappa$.

## 4. Splitting and the endomorphism algebra

Every closed submodule $U$ of a complete module $V$ has a closed complement. Choose a maximal family of cyclic submodules independent from one another and from $U$ jointly. As in (7), the sum with $U$ is dense. The two projections onto $U$ and onto the algebraic sum of the cyclic submodules are $A$-linear, hence contractive. They extend to complementary projections onto $U$ and the closure of that sum. The same argument works for any finite number of independent closed submodules, whose sum is already closed by the finite product bounds.

Every $A$-linear map between complete separated modules has closed image. Its kernel is closed, and the map on a chosen closed complement to the kernel is an isometry onto its image. A second splitting at the target then gives an inner inverse. In particular (5) is von Neumann regular.

A stronger consequence is that every separated complete module $V$ is algebraically injective as a left $A$-module. A map from a left ideal $J$ to $V$ is contractive and extends to $\overline J=Ap$, then to $A$ by the projection $b\mapsto bp$. This ideal extension property suffices directly. To extend a map from a submodule $S$ of an arbitrary module $M$, take a maximal partial extension with domain $T$. For $x\in M\setminus T$, map the left ideal $\{a:ax\in T\}$ by $a\mapsto h(ax)$ and extend to $A$. If $v$ is the image of $1$, then $h(t)+av$ is a well-defined extension at $t+ax$. This contradicts maximality.

In (8), an endomorphism is specified by an arbitrary choice of a vector $v_i\in e_i V$ for every $i$, sending $b_i\in Ae_i$ to $b_i v_i$ and summing on finite lists. The map extends uniquely since it is contractive. In row notation its coefficients satisfy $b_{ij}\in e_iAe_j$ and each fixed row obeys (10). No uniform tail bound over all rows is required.

## 5. The canonical regular realization

Use the rational vector space $V=A$ with the left regular action and the interpretation $P(A)=pA^m$ from Section 2. Its metric is $\ell(a-b)$, and it is complete and faithful. Formula (5) becomes
$$
                E_D(A)=A^{\rm op},\qquad T(a)=a\,T(1).
 \tag{12}
$$
This construction is intrinsic to the distinguished graph algebra. It uses no chosen ambient arithmetic scalars.

If a group $\Gamma$ acts on labels preserving all rational operations and ranks, let $\alpha_g$ act on $A$ by transporting graphs. The equations for graph addition, composition and rational multiplication make this a group action by rational algebra automorphisms. The maps $a\mapsto\alpha_g(a)$ genuinely implement this group on $V=A$, since they carry $pA^m$ to $\alpha_g(p)A^m$, the interpretation of $gP$. If the label action is faithful so is this implementing action. Alternatively simply omit these maps. The definition of $E_D$ does not require commuting with them. Imposing that additional condition on (12) gives the opposite of the fixed subalgebra.

If $D_2$ is separable, so is this realization, by the graph distance formula. Any family in $E_D(A)$ with pairwise invertible differences is countable, because the corresponding elements of $A$ have pairwise distance one. The same bound holds even for pairwise injective differences, since right multiplication by $b$ with zero kernel on $A$ forces $\operatorname{im}b=W$. Otherwise a nonzero projection along $\operatorname{im} b$ annihilates $b$ on the left. More generally, on any nonzero separated module of infinite density bound $\kappa$, a family of $A$-linear operators with pairwise injective differences has size at most $\kappa$. Evaluate at one nonzero vector. Each difference is isometric, so the resulting vectors are separated by that vector's positive size.

In the Gaussian application $A$ has rational dimension exactly $\mathfrak c$. Separability gives the upper bound on cardinality. Continuum many distinct cut projections for a single continuous nondegenerate score give the lower bound. An uncountable rational vector space has dimension equal to its cardinality. The regular module is thus a direct alternative to the [categorical countability construction](COUNTABLE.md) once all complements have been established. This does not assert a least faithful submodule under inclusion.

## 6. Universal actions by the matrix rank completion

Assume now that for every nonzero idempotent $e\in A$ and positive integer $d$, the distinguished summand $eW$ splits into $d$ isomorphic distinguished summands with distinguished projections and isomorphisms. Let $F$ be a field in the center of $A$, for example $\mathbb Q$. Write
$$
         \mathcal R_F=\widehat{\bigcup_{n\ge1}M_{n!}(F)}
 \tag{13}
$$
for the completion in normalized matrix rank, with each inclusion given by identical blocks. Transposition induces an anti-automorphism. All ring operations are continuous by the rank inequalities. One can also use any increasing chain of dimensions each dividing the next, as long as every integer divides a dimension eventually. Both versions have the same direct limit over all dimensions under divisibility, with the stipulated block inclusions.

Each nonzero corner $eAe$ contains an isometric unital copy of (13) for the metric normalized by $\ell(e)$. Start with scalar multiples of $e$. Given matrix units of size $m$, divide their first diagonal summand into $d$ equivalent pieces and take matrix units there. Transport them to the other summands by the old units, obtaining size $dm$. Explicitly if the old units are $u_{ij}$ and the corner units $w_{ab}$ in $u_{11}Au_{11}$, the new units are
$$
                         u_{i1} w_{ab} u_{1j}
$$
with row $(a,i)$ and column $(b,j)$. Summing on $a=b$ recovers $u_{ij}$, so the embedding is the indicated block inclusion. Each new diagonal has the same rank, since the partial isomorphisms preserve rank. For a matrix over $F$, elimination by invertible matrices reduces it to a diagonal of ones and zeros. Its relative rank in the corner is therefore exactly normalized matrix rank. Iterating and completing proves the claim.

On a summand $Ae$ of (8), choose this embedding $\iota_e$ and act by
$$
                  T_b(x)=x\,\iota_e(b^{\mathsf t}),\qquad b\in\mathcal R_F .
$$
Transposition corrects the order of right multiplication. This is a faithful unital action by $A$-linear maps. On the algebraic direct sum choose such an action on each summand. Every operator is contractive and extends to the completion. All multiplication and addition identities persist by density. This proves the existence in $E_D(V)$ of a copy of $\mathcal R_F$, restricting to the original central action of $F$. In particular the same assertion holds for any unital subalgebra of (13). These choices are individual to the realization. They need not commute with implementing relabeling maps, and their graphs need not themselves be distinguished.

## 7. Countable fields in the matrix rank completion

Here is a direct construction. Suppose $F$ is countable and $K/F$ is a countable commutative field extension. Choose a finite or countable transcendence basis $(t_i)$, and put $L=F(t_i:i\ge1)$ with the evident change for a finite list.

Use a dimension chain in (13) consisting of tensor factors. Reserve one sequence of factors of sizes $2,3,4,\ldots$ for later matrix units. For each $i$ take an additional infinite sequence of two-dimensional factors. Interleave these countably many factors, preserving the order in each sequence. Appending factors on the left corresponds to repeating the old block. On the first $k$ two-dimensional factors assigned to $i$, let $S_{i,k}$ shift the standard basis with indices $0,\dots,2^k-1$ one place upwards, sending the last basis vector to zero, and act as the identity on all other factors. Within this sequence the oldest factor carries the least significant bit. The distance from $S_{i,k+1}$ to the repeated $S_{i,k}$ is $2^{-k-1}$, since just one transition across the middle is restored. The limits $S_i$ exist and commute with each other and with the reserved factors.

Every nonzero polynomial $P$ in finitely many $S_i$ has rank one in the normalized metric. At common side length $2^k$ its finite approximant is multiplication by $P$ on the monomial box, discarding exponents outside the box. It is injective on the smaller box of side $2^k-\deg P$ by the domain property. The relative dimension of that smaller box tends to one. Also every element of rank one in (13) is a unit. Approximate it by finite matrices, complete each to an invertible matrix by a perturbation of rank equal to its rank deficit, and use
$$
              u^{-1}-v^{-1}=u^{-1}(v-u)v^{-1}
$$
to see that their inverses are Cauchy. The limits are mutual inverses. Consequently $t_i\mapsto S_i$ embeds $L$ into (13).

The reserved factors now give commuting matrix units relative to $L$ of every factorial size and hence compatible embeddings of $M_m(L)$ for all $m$, repeating by diagonal blocks when $m$ divides a larger size. These unital maps are injective by simplicity of a matrix algebra over a field. Finally write $K$ as the increasing union of finite extensions $K_j/L$, starting with $K_0=L$. Embed each by left multiplication on itself over $L$, and at step $j+1$ concatenate copies of the preceding $L$-basis multiplied by a $K_j$-basis of $K_{j+1}$. Then the preceding action repeats in identical blocks. The compatible embeddings realize all of $K$ in (13).

Taking $F=\mathbb Q$, Sections 5–7 prove the asserted exact statement about fields that act in every complete realization. This concerns fields of **operators preserving distinguished predicates**. Their graphs can lie outside the distinguished labels. It imposes no restriction on additional uncountable fields in individual nonseparable realizations.

## 8. A corner criterion for general division rings

Here we allow all complete faithful realizations, without prescribing relabeling maps, and do not assume divisibility. For any simple nonzero unital $\mathbb Q$-algebra $S$ the following statements are equivalent.

1. Every such representation $V$ admits a unital embedding $S\hookrightarrow E_D(V)$.
2. For every nonzero idempotent $e\in A$ there is a unital embedding $S\hookrightarrow(eAe)^{\rm op}$.

This includes all characteristic-zero division rings, without a commutativity assumption. The second condition suffices by (8) and the diagonal construction of Section 6.

For necessity let $Z=\bigvee_{b\in A}\operatorname{im}(be)$ and take a distinguished projection $z$ onto $Z$. The subspace $Z$ is invariant under $A$. Indeed $a^{-1}Z$ contains every $\operatorname{im}(be)$, so it contains their join. Thus $(1-z)Az=0$. Regularity gives $zA(1-z)=0$ as well, since every $u=z a(1-z)$ satisfies $u=u v u$ for some $v$. Hence $z$ is central, and $ze=e$. The annihilator in $A$ of $Ae$ consists precisely of elements $a$ satisfying $az=0$, by the definition of $Z$ and the kernel test. Consequently
$$
                         V=Ae\oplus A(1-z)
$$
is faithful and complete. The two summands are separated by the central action of $z$, so (5) maps unitally onto $\operatorname{End}_A(Ae)=(eAe)^{\rm op}$ by restriction. Compose the presumed embedding into (5) with this restriction. The map is unital with nonzero target, hence injective by simplicity. This proves the criterion.
