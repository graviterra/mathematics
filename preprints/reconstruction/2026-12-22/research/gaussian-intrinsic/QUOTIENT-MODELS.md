# The same maximal quotient ring acts on every nonsingular envelope

**Graviterra · Gaussian flags and reconstruction · Written proofs**

Use [QUOTIENT §§1–2](QUOTIENT.md). Write $D_0$ for the finite constructions from the completed old Gaussian labels and the named division ring $K$, $D_1$ for the rank completion, and $D_\cap$ for the intersections of finite constructions. Use the right amenability and size hypotheses on $K$ of that note. As there, $A$ is the old graph algebra,
$$
       S=A\otimes_B K,\qquad Q=Q^l_{\max}(S),\qquad
       C=\text{graph algebra of }D_1 .
$$
We use the description of $Q$ inside $C$ and its injectivity and nonsingularity over $S$ from those sections. In particular $D_\cap$ consists exactly of the images of idempotent matrices over $Q$. To see this last assertion directly, an intersection label has an old complement, so projection onto it along that complement has graph in $D_\cap$. Conversely finite rational operations preserve $D_\cap$ by taking decreasing finite approximations and using rank continuity and monotonicity.

Let $H$ be **any injective nonsingular left $S$-module faithful over $A$**. There is no bound on its size, no free-copy hypothesis, and no assumption of an interpretation of $D_1$ on its vectors. This includes every finite-observation class of [SCALAR-MODULES](SCALAR-MODULES.md), including those with no complete enlargement on the same vectors.

**Theorem.** The given action of $S$ on $H$ extends uniquely to $Q$. All labels in $D_\cap$ have their canonical interpretation on $H$ by literal intersections, with coset intersection for arbitrary consistent families. Write $\tau(x)$ for the least such label containing a finite tuple $x$. Put $E=\operatorname{End}_S(H)$ and $G=E^\times$. Then
$$
 \boxed{\begin{aligned}
       Gx&=\{y:\tau(y)=\tau(x)\},\\
       Gx-Gx&=Ex=\tau(x)(H),\\
       G'&=E'=Q\quad\text{in }\operatorname{End}_{\mathbb Q}(H).
 \end{aligned}}                                                   \tag{1}
$$
Thus bijections recover the whole maximal left quotient even on models with no independent free pair over $S$. In particular one can use (1) on the regular envelope $H=Q$ or on an envelope of a single proper projective summand with full central carrier.

## 1. The action and the literal labels

For $q\in Q$ put $I_q=\{a\in S:aq\in S\}$. This left ideal is essential. For $x\in H$ solve
$$
                     a y=(a q)x\qquad (a\in I_q).
$$
The right hand side defines an $S$-linear map on $I_q$, so injectivity gives a solution and nonsingularity gives uniqueness. Define $qx=y$. Additivity in the vector follows from uniqueness. Additivity in the scalar follows by testing on the intersection of two essential ideals. For products $q q'$ test on $\{a\in I_q:a q\in I_{q'}\}$, also essential by the ideal calculation of QUOTIENT. This gives the module laws and agrees with $S$, and every extension must have these values. Every $S$-map between such modules is automatically $Q$-linear by uniqueness.

This action is faithful. For $0\ne q\in Q$ old transversality takes its image onto a nonzero old summand $pW$ by an old map $b$. In the reference take a generalized inverse $v$ of $bq$ over $Q$, so $p=bqvp$. Hence an operator annihilating $H$ cannot be such a $q$. Generalized inverses of all rectangular matrices over $Q$ are available by splitting the kernel and image along old complements as in QUOTIENT.

Interpret $P\in D_\cap$ by $P(H)=pH^m$ for a projection onto $P$. This is independent of the chosen projection, since two choices $p,q$ satisfy $pq=q$ and $qp=p$. All finite operations and inclusion tests agree by the split kernel and image identities and faithfulness, as in [MODULES §2](MODULES.md). In particular the finite labels agree with their original definitions.

To see literal arbitrary intersections, the reference module $W$ of QUOTIENT separates points of $H$ by $S$-linear maps. Indeed for $x\ne0$ choose a nonzero left ideal $J\subseteq S$ disjoint from its annihilator. Then $Jx\simeq J$ maps injectively to the copy of $S$ in $W$. Extend this map to $H$ by injectivity of $W$ over $S$ from [INJECTIVE §6](INJECTIVE.md). Its value on $x$ is nonzero. These separating maps commute with $Q$ by the first paragraph. Hence if all $p_i$ fix a tuple in $H$, projection onto the meet of their images fixes it as well, by testing in $W$ and using literal intersections there.

Every label of $D_\cap$ is a common kernel of rows over $S$, by the row-kernel identity and literal intersections. For any consistent family of its translated conditions on a tuple, prescribe the translated right sides as the values of an $S$-linear map on the span of those rows in a free left module. Every relation among rows is finite, so the finite intersection property makes this well defined. Injectivity of $H$ extends it to the free module, giving a common solution.

## 2. The finite tuple orbits

Write $\tau(x)=\operatorname{im}p$ abstractly, for $p$ an idempotent matrix over $Q$. A row over $Q$ kills $x$ precisely when it kills $p$, since its kernel belongs to $D_\cap$. Thus the submodule generated by an $m$-tuple $x$ over $Q$ satisfies
$$
                         X=Qx_1+\cdots+Qx_m\simeq Q^{1\times m}p.
$$
In particular $X$ is injective over $S$, being a summand of a finite sum of copies of $Q$. It splits in $H$ by an $S$-linear and hence $Q$-linear projection. The same applies to every finitely generated $Q$-submodule.

If $y\in\tau(x)(H)$, the rule $x_i\mapsto y_i$ gives a well-defined $Q$-linear map of these generated submodules. Extend by zero on a complement, proving $y\in Ex$. The reverse inclusion follows by preservation of idempotent images. If $\tau(y)=\tau(x)$ the rule is an isomorphism $X\to Y$.

Within $Z=X+Y$ split off $X$ and $Y$ separately. Their complements are isomorphic. In detail, for finite projectives over $Q$, maps of row modules are right multiplications by matrices, corresponding in reverse direction to maps of the column images in $D_\cap$. Isomorphism is equivalent to equality of local rank profiles. Necessity uses rank-nullity, and sufficiency follows by taking each column image isomorphically onto an old label by [NONAMBIENT §3](NONAMBIENT.md). The restricted old maps and their inverse graphs belong to $D_\cap$, and old images of the same profile are isomorphic. Profiles add on direct sums by the block matrix description, so equal profiles of $X$ and $Y$ cancel within $Z$. Extending the rule by the complement isomorphism and the identity off $Z$ proves the first equality in (1).

For $y\in\tau(x)(H)$ the original rule can instead be extended by zero to an endomorphism $f$ of $Z$. Write $f=u e$ for a projection $e$ and a unit $u$ on $Z$. Indeed take $e$ onto a complement of the kernel, and extend the isomorphism from that complement to the image of $f$ by the same cancellation. These splittings exist by regularity of matrices over $Q$, restricting to the idempotent corner for $Z$. Now
$$
                    f=u(1+e)-u
$$
is a difference of two units, since $1+e$ has inverse $1-e/2$. Extending both units by the identity off $Z$ proves the second equality in (1).

## 3. The commutant with no free-pair assumption

Let $T$ be a rational endomorphism commuting with $G$. Its graph is $G$-invariant and therefore contains $\tau(x,Tx)(H)$ for every $x$, by the difference-of-orbits identity. Every old central event $z$ commutes with $T$ since $1-2z\in G$.

Choose a countable partition into positive old central events $z_j$ and vectors $x_j$ such that on piece $j$ the local rank of $\tau(x_j)$ is bounded below by a positive constant. Indeed their positive loci cover the chamber in the measure algebra by faithfulness. Otherwise a nonzero central event annihilates all of $H$. Take the countable subcover of the threshold sets given by finite unions of measures approaching the supremum, and disjointize.

On piece $z=z_j$ choose $n$ with $h_{\tau(x_j)}\ge1/n$ there. Split the piece into $n$ old unary summands of equal local rank $1/n$. By old transversality there are old maps $b_i=z b_i$ taking $\tau(x_j)$ onto these respective summands. For example use the target summand projection after an optimal old map into the quotient by its kernel. For $u_i=b_i x_j$ we have $\tau(u_i)=b_i\tau(x_j)$ by testing images and preimages, which preserve $D_\cap$. Therefore
$$
                   R_j=\sum_{i=1}^n \tau(u_i,Tu_i)
$$
is an intersection label whose interpretation lies in the graph of $T$ and projects onto the entire $zH$. Its interpretation is precisely the restriction of that graph to the central piece.

Consequently the graph of $T$ is defined by the intersection-label conditions $(z_jx,z_jy)\in R_j$ for every $j$. The pieces separate points by literal meets in Section 1. This is a total graph already in the reference, since zero vertical kernel and full domain are reflected by the faithful label interpretation. Its operator belongs to $Q$, proving $G'\subseteq Q$. The reverse inclusions $Q\subseteq E'\subseteq G'$ follow from Section 1.

## 4. Closed invariant subspaces and joins from below

For vectors write $|x|_0=r(\tau(x))$, the infimum of the ranks of the finite labels containing $x$. It is a separated additive-group norm by literal meets, the triangle inequality for sums of supports and strictness. In finite powers the analogous size lies between the maximum and sum of the component sizes. For any completed label $L\in D_1$ define
$$
        L_*=\bigvee\{P\in D_\cap:P\subseteq L\},
       \qquad
        X_L=\{x\in H^m:\tau(x)\subseteq L\}.
$$
These are abstract joins in $D_1$, with no interpretation of $L$ on $H$ assumed. In fact $L_*=L$ for every $L$. Choose finite labels $P_j$ at rank distance less than $2^{-j}$ from $L$. The tail meets $Q_n=\bigwedge_{j\ge n}P_j\in D_\cap$ lie in $L$ by rank continuity, since $Q_n\subseteq P_j$ whenever $j\ge n$. Subadditivity of codimension in $L$ gives
$$
               r(L)-r(Q_n)\le\sum_{j\ge n} 2^{-j}.
$$
Thus $Q_n$ increase to $L$. It follows that
$$
 \boxed{\quad L\longmapsto X_L\quad\text{is an order isomorphism from }
       (D_1)_m\text{ onto the }|\cdot|_0\text{-closed }
                   G\text{-invariant rational subspaces}.\quad}  \tag{2}
$$

Indeed $X_L$ is linear by support subadditivity under sums and invariant by (1). It is closed since the rank distance between $\tau(x)$ and $\tau(y)$ is bounded by $2|x-y|_0$ by applying support subadditivity in both directions. For each $P\in D_\cap$ the join of the supports of the tuples of $P(H)$ equals $P$ in $D_1$. For the full unary space this follows from the finite covering on each central piece in Section 3. For the full product use the individual axes, then project by an idempotent onto $P$. Images of increasing finite sums converge to the image of the join by rank continuity. Hence the join of $\tau(x)$ for $x\in X_L$ equals $L_*=L$.

Conversely let $Y$ be a closed invariant subspace. Put $L=\bigvee_{x\in Y}\tau(x)$. Each $\tau(x)(H)$ lies in $Y$ by (1). Choose finite sums $P_j$ of these labels increasing to $L$ in rank and choose projections $p_j$ over $Q$ onto them. For $x\in X_L$ we have $p_jx\in Y$ and
$$
        |x-p_j x|_0=r((1-p_j)\tau(x))
          \le r((1-p_j)L)=r(L)-r(P_j)\ \longrightarrow 0 .
$$
This proves $Y=X_L$ and hence (2).

### A proper dense domain

For the shear there is an explicit $c\in C$ whose graph is a join from below of finite labels, while its least intersection label from above is the entire binary space. In particular the corresponding subspace in (2) is the graph of an operator defined on a proper dense subspace of $H$, closed for $|\cdot|_0$ and commuting there with $G$. It has no total $G$-equivariant linear extension.

Choose pairwise orthogonal old projections $q_j$ of local rank $2^{-j}$, $j\ge1$, exhausting the identity. For every $j$ choose old maps $b_{ji}=b_{ji}q_j$, $1\le i\le2^j$, whose images are the parts of an old partition of the whole space into $2^j$ equal summands. Put
$$
                       c=\sum_{j\ge1}\sum_{i=1}^{2^j} t^{ji} b_{ji}.
$$
Each inner sum has rank at most $2^{-j}$ since it factors through $q_j$. Thus the series converges in operator rank. Writing $e_N=\sum_{j\le N}q_j$, we have $ce_N\in A[t]$ and $\Gamma_c$ is the increasing rank limit of its restrictions to $e_N$. If $a,b\in A[t]$ satisfy $a+bc=0$, multiply on the right by $q_j$ for $j$ exceeding both degrees. Then
$$
                    a q_j+\sum_{i=1}^{2^j}t^{ji} b b_{ji}=0 .
$$
These polynomial blocks have disjoint degree ranges. Faithfulness of the polynomial representation implies $b b_{ji}=0$ for all $i$ and hence $b=0$, then $a=0$. Clearing scalar denominators proves that no nonzero row over $S$ kills $\Gamma_c$. By the row-kernel theorem its finite hull is the entire binary space.

It follows that $X_{\Gamma_c}$ has zero vertical kernel, since its tuples have supports contained in $\Gamma_c$. Its domain contains each $e_N H$, hence is dense even for the old metric by the tail projection estimate. If it admitted a total $G$-equivariant linear extension, the extension would be an operator of $Q$ by (1). Its graph would contain every $\tau(x)$ for $x\in X_{\Gamma_c}$, hence their join $\Gamma_c$. Two total graphs with one containing the other coincide, contradicting the full finite hull. This also proves that the domain is proper. Closedness for the old metric follows as well because $|\cdot|_0$ is bounded by old size. The distinction here is between closed invariant subspaces and total invariant graphs.


## 5. The full completed ring from partial operators

Use $|\cdot|_0$ on $H$ for all domains, closures and products below. Consider rational linear operators $T$ on $G$-invariant rational subspaces of $H$ such that $T(gx)=gT(x)$ on the domain for every $g\in G$. Let $\mathcal T$ consist of those with **dense domain and closed graph in $H\times H$**. Use ordinary sums on common domains and ordinary compositions on their natural domains, followed by closing the graphs.

**Theorem.** These operations are well defined on $\mathcal T$ and
$$
          \boxed{\quad C\simeq\mathcal T,\qquad
               c\longmapsto T_c,\qquad \Gamma(T_c)=X_{\Gamma_c}.\quad}   \tag{3}
$$
Every equivariant linear operator on any invariant domain is automatically contractive and closable. If its domain is dense, its closure is its unique maximal equivariant extension. Under (3) the everywhere-defined members are exactly $Q$. In particular the difference between the maximal left quotient and the full completion is intrinsic to the same vector data, even for $H$ admitting no complete enlargement on its own vectors.

To prove this, first note that for a rational matrix $u$ between tuple sorts,
$$
         \tau(ux)=u\tau(x),\qquad \overline{uX_L}=X_{uL}.
                                                                    \tag{4}
$$
The first equality follows by testing images and preimages in $D_\cap$. For the second, the left side is a closed invariant subspace. The join of the supports of the tuples of $uX_L$ is $uL$ by the first equality and continuity of images on increasing finite sums. Closure does not enlarge that join, since $X_{uL}$ is closed by (2). Hence (2) proves (4).

For an equivariant $T$ let $(x,y)$ be a point of its graph. The entire space $\tau(x,y)(H)$ lies in the graph by (1), with no closedness assumption. This label thus has zero vertical kernel by faithfulness. Rank-nullity and (4) give
$$
                   |y|_0\le r(\tau(x,y))=r(\tau(x))=|x|_0 .
$$
This proves contractivity and ensures the graph closure in $H\times H$ is a graph. Every equivariant extension from a dense domain is contained in that closure, by applying contractivity to any approximating sequence from the original domain. The closure is itself equivariant since the group acts isometrically, proving maximality.

For $c\in C$ the subspace $X_{\Gamma_c}$ has zero vertical kernel by inclusion and is dense on its first projection by (4). Conversely a member of $\mathcal T$ has graph $X_L$ for some $L\in D_1$. The vertical intersection of $L$ is zero by (2), which preserves meets. Its first projection is full by (4) and the density of the domain. Thus $L=\Gamma_c$ for a unique $c\in C$. If $c\in Q$ its graph is in $D_\cap$, so $X_{\Gamma_c}$ is the graph of its total action on $H$. In the other direction a total equivariant operator belongs to $Q$ by (1).

For multiplication, in the reference use the label $L$ of triples $(x,y,z)$ subject to $(x,y)\in\Gamma_c$ and $(y,z)\in\Gamma_d$. The space $X_L$ on $H$ is given by the same two partial graph conditions, by (4) on tuple supports. Thus projecting to $(x,z)$ gives the natural composition $T_dT_c$ before closing. Its closure is $T_{dc}$ by (4). Its domain is dense by applying (4) to the first projection. For addition take the label of triples with $(x,y)\in\Gamma_c$ and $(x,z)\in\Gamma_d$, then the map $(x,y,z)\mapsto(x,y+z)$. This proves (3) including its ring operations.

The original rank on $C$ is also recoverable. More generally for every completed label $L$,
$$
                        r(L)=\sup_{x\in X_L} r(\tau(x))
$$
holds if $H$ contains enough independent free vectors for the tuple arity. Without that hypothesis use instead
$$
               r(L)=\sup_{\substack{x_1,\ldots,x_n\in X_L\\ n<\infty}}
                              r\left(\sum_{j=1}^n\tau(x_j)\right).
$$
The latter follows from (2), since all finite sums are intersection labels, whose ranks are infima of ranks of finite observations. For the former take an independent list $w$ over $S$ of length equal to the arity of $L$. Its support is full by the row-kernel criterion. If $p$ projects onto any intersection label inside $L$, then $\tau(pw)=\operatorname{im}p$ by the image and preimage argument over $Q$. These ranks approach $r(L)$ as shown in Section 4. Finally take the closed image of $T_c$ and apply this description to $L=\operatorname{im}c$ via (4).

