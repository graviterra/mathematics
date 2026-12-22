# Vector growth, multiplicity and the missing vectors of the rank completion

**Graviterra · Gaussian flags and reconstruction · Written proofs**

Use the setting of [SCALAR-MODULES](SCALAR-MODULES.md).
Write $D$ for the completed old diagram, $A$ for its graph algebra, $B$ for its field of constants, and $K$ for a right amenable division ring over central $B$ with $|K|\le\mathfrak c$. Put $S=A\otimes_B K$. Assume the hypotheses of the classification there on a faithful complete old realization of size at most continuum. In particular the action realizes every finite test over all old parameters, with the stated intersections and coset property. Equivalently the $S$-module $H$ is injective and nonsingular.

Write $D_0$ for the finite tests with the $K$-graphs and $D_1$ for their abstract rank completion, computed in the ranked reference of that note. Let $C_0,C_1$ denote their algebras of total maps with distinguished graph. The labels of $D_0$ act on $H$. No action of $D_1$ on these vectors is assumed. Use the notation
$$
       F=\bigoplus_{i\in I}Sp_i\ \subset H,\qquad
       p_i^2=p_i\ne0,\quad p_i\in A,
$$
for any essential sum as in the classification. Its central carriers cover the chamber.

**Main result.** A metric computed entirely from old tuple supports and the named operators recovers both multiplicities. Its completion $N$ is a canonical complete realization of $D_1$ and satisfies
$$
       N\simeq \widehat{\bigoplus}_{i\in I}C_1p_i,\qquad
       \boxed{\quad
       N/H\simeq_S
       \begin{cases}
             0 & [K:B]<\infty,\\
             E_S(S^{(\mathfrak c)}) & [K:B]=\infty.
       \end{cases}\quad}                                            \tag{1}
$$
The second line gives the *entire reference action* on the quotient, even when $H$ is itself the reference action. The short exact sequence splits over $S$. In infinite degree the metric used here differs both from the old metric and from the metric of every separately chosen enlarged realization on the same vectors.

For one operator $T$ in [ENVELOPES](ENVELOPES.md) take $K=B(t)$. Every nonzero polynomial over $B$ acts bijectively by the finite identities, so this passage adds no finite tests. The essential sum over $R=A[t]$ extends to one over $S$ with the same $p_i$, by clearing finitely many central denominators. The isomorphism to the reference action in (1) then also matches $T$ as a single operator.

## 1. An exact formula for finite-test support

For a finite tuple $x$ in $H$ define
$$
 \tau(x)=\bigwedge_{\substack{P\in D_0\\ x\in P(H)}}P\quad\text{in }D_1,
       \qquad h(x)=r(\tau(x)).
$$
Equivalently $h(x)$ is the infimum of the ranks of these finite tests. Finite intersections are allowed, and a decreasing sequence of finite intersections approaching the infimum has the required meet by rank continuity and strictness. There is no need to interpret $\tau(x)$ on $H$.

For any nonzero finite-dimensional $B$-subspace $L\subseteq K$, take a basis $(w_1,\ldots,w_s)$ and write $H_Lx=(w_1x,\ldots,w_sx)$, with operators acting on each tuple entry. The rank of the old support is independent of the basis by the old invertible coordinate change. Then
$$
          \boxed{\quad h(x)=\inf_L\frac{r_D(\sigma_D(H_Lx))}{\dim_B L}.\quad}       \tag{2}
$$
The ratios tend to this infimum along any family for which $\dim_B(L+\sum_{c\in J}Lc)/\dim_B L\to1$ for every finite $J\subset K$. For a single operator a simpler formula holds,
$$
          h(x)=\lim_{n\to\infty}
             \frac{r_D(\sigma_D(x,Tx,\ldots,T^{n-1}x))}{n}.           \tag{3}
$$

Indeed, for the old support $P_L$ of $H_Lx$, the finite label of tuples $y$ such that $H_L y\in P_L$ contains $x$ in $H$. Its rank is at most $r_D(P_L)/s$ by the independent-list estimate in the reference. This proves the lower bound for every ratio.

For the other direction fix any finite test $P$ containing $x$. Present it by matrices over $S$ as $P=G(\ker M)$ on $a$ input slots. When $L'\supseteq L$ contains all needed right translates of $L$, the coefficient transfer of [NONAMBIENT §1](NONAMBIENT.md) supplies an old label $\widehat P$ of rank at most
$$
              s\, r(P)+a(\dim_B L'-s)
$$
containing $H_Lx$. The rank bound is computed in the reference. The containment holds on $H$ by applying the coefficient matrices to the list of translated witnesses for $x$. Amenability now proves (2) and the limiting assertion. For (3) take polynomial matrices, expanding inverse graphs by witnesses, and lengths $n,n+d$ of powers of $t$ for their maximum degree $d$.

For unary vectors $d_h(x,y)=h(x-y)$ is a metric. Vanishing at a vector forces the vector into the zero meet, which is literal by hypothesis. The triangle inequality follows by adding finite labels. For finite tuples the size lies between the maximum and the sum of the component sizes, and is continuous for the product metric, by subadditivity. Matrices of $C_0$ are contractive for these tuple sizes, by finite images. In particular $h(cx)\le\min(h(x),\ell_1(c))$ for unary $c\in C_0$, where $\ell_1$ is the enlarged image rank. Every $S$-linear map between two such modules preserves finite predicates by inclusion, by their matrix presentations. Consequently these maps commute with $C_0$ and contract $d_h$.

## 2. The completion as an explicit module

Every finite label has an old complement by [NONAMBIENT §3](NONAMBIENT.md), so it is the image of an idempotent matrix over $C_0$. Matrices over $C_0$ have inner inverses there by splitting kernel and image. Moreover $C_0$ is dense in $C_1$ for operator rank. Indeed approximate a graph by finite relations $P$. Split off the vertical part of $P$ inside $P$ by intersecting with an old complement to the vertical part. Extend the resulting map on its domain by zero on an old complement of that domain. The rank distance from $P$ to this finite graph is at most the vertical rank plus the domain codimension. Both tend to zero by rank continuity.

Let $g_i\in F$ denote the generator corresponding to $p_i$ in coordinate $i$. For any finite list of distinct indices the least **finite** test containing the list $(g_i)$ is the product of the $p_i$ images. In fact every finite test is an intersection of kernels of rows over $S$ by [NONAMBIENT §5](NONAMBIENT.md). This intersection is literal in $H$ since the meet is finite. Each such row killing the generator list satisfies $a_i p_i=0$ for every coefficient by independence. Thus its kernel contains the product. Taking images under any finite matrix $M$ over $C_0$ preserves this least-label assertion by testing preimages. It follows that
$$
                       h(Mg)=\ell_1(M\,\operatorname{diag}(p_i)).   \tag{4}
$$
Hence the map $\bigoplus C_0p_i\to H$ sending $(c_i p_i)$ to $\sum c_i g_i$ is an isometric injection for the row rank metric. This applies to tuple ranks as well, using a matrix of rows.

Its image $C_0 F$ is dense in $H$ for $d_h$. Given $x\in H$, the left ideal $J=\{s\in S:sx\in F\}$ is essential. Indeed a nonzero left ideal either kills $x$ or sends it to a submodule meeting $F$ nontrivially. In the reference,
$$
                           \bigwedge_{s\in J}\ker s=0.
$$
Otherwise an old map $b=pb$ takes that meet onto a nonzero old summand $pW$ by transversality. Every $ab\in J$ then satisfies $ap=0$, so $ab=0$, contradicting essentiality since $Sb\ne0$. Take a finite column $u$ with entries in $J$ and kernel rank below $\epsilon$. For an inner inverse $v$ of $u$ over $C_0$ we have $vux\in C_0 F$ and $x-vux\in\ker u(H)$, proving the approximation.

By (4) and density of $C_0$ in $C_1$, the metric completion is therefore
$$
                  N=\overline{H}^{\,d_h}
                   \simeq \widehat{\bigoplus}_{i\in I}C_1p_i .
$$
The action of $C_1$ is canonical since the action of $C_0$ extends continuously in the operator and vector variables. This module is faithful. For example, if $0\ne c\in C_1$, some $p_i$ has positive local rank on a positive piece where $c$ has positive local rank. By old transversality some old $b$ sends the image of $p_i$ partly outside $\ker c$, so $c b p_i\ne0$. The [module theorem](MODULES.md) identifies $N$ as a complete realization of $D_1$. Its enlarged tuple support rank restricts to $h$ on $H$, by (4) and continuity, and the enlarged least support of $x\in H$ is precisely $\tau(x)$. Indeed it is contained in each finite test containing $x$, and ranks already agree. Here finite terms agree on $H$ by their $C_0$-idempotents.

## 3. Recovering both multiplicities

Let $z$ be a nonzero old central event, and $\ell$ the old rank. The first profile is
$$
      \boxed{\quad m_H(z)=\sup_{x\ \text{finite tuple in }zH}h(x)
                         =\sum_i\ell(zp_i).\quad}                  \tag{5}
$$
The lower bound uses lists of the $zg_i$ and (4). For the upper bound approximate every tuple by finite matrices applied to these generators, again using (4).

For the second profile use the least size of a set $X\subseteq zH$ whose $C_0$-span is $d_h$-dense in $zH$, truncated below at $\aleph_0$. Then
$$
 \boxed{\quad
    \kappa_H(z)=\max(\aleph_0,\min |X|)
                  =\max(\aleph_0,|\{i:zp_i\ne0\}|).
 \quad}                                                          \tag{6}
$$
The active generators suffice. Every vector in $N$ uses at most countably many coordinates by approximation by finite rows, and coordinate projections are continuous. The closed span of $X$ cannot introduce new coordinates, proving the reverse inequality. In fact
$$
              \operatorname{dens}(zH,d_h)=\max(|K|,\kappa_H(z)).
$$
For the upper bound use the rank density bound $\max(|K|,\aleph_0)$ for $C_1$, by the separable old labels and finite operations. For the lower bound any dense set generates a dense span. The set of vectors $c z g_i$ for $c\in K$ and one active $i$ has pairwise distance $\ell(zp_i)>0$, since every nonzero scalar acts invertibly.

Thus for countable $K$, including the single-operator problem, the second profile is simply the density in the orbit growth metric. For uncountable $K$ the cardinality of the scalars can mask that profile in the ordinary density. Equations (5) and (6) give the two invariants of [SCALAR-MODULES §3](SCALAR-MODULES.md) and therefore classify the action up to simultaneous old isomorphism.

## 4. The exact quotient at infinite degree

If $d=[K:B]<\infty$, use $L=K$ with a basis starting with $1$ in (2). Its ratio attains the infimum by the limiting assertion. Projection onto the first coordinate gives $|x|_D\le d h(x)$, while $h(x)\le |x|_D$ always. The old completeness of $H$ gives $N=H$.

Suppose henceforth $[K:B]=\infty$. We construct $\mathfrak c$ vectors in $N$ independent over $S$ **modulo $H$**. Take a countable partition into positive old central events $z_j$ on each of which some $p_{i(j)}$ has local rank bounded below by a positive constant. Such a partition exists by coverage and the countable sup property of the finite measure algebra. Explicitly, take a countable subfamily of sets $\{h_{p_i}\ge 1/n\}$ whose union has supremal measure among finite unions, then disjointize.

Work first on one such event $z$, writing $p$ for its indicated idempotent, and in that coordinate $z C_1p$. Choose mutually orthogonal old idempotents $q_k\le zp$ of local rank $2^{-k}$ on $z$ for every sufficiently large $k$. This is possible by old rank selection since the tail sum is below the positive lower bound. For each $k$ choose old maps $b_{ki}=b_{ki}q_k$, $1\le i\le 2^k$, taking $q_kW$ onto the respective parts of an old decomposition of $zW$ into $2^k$ equal pieces.

Use the disjoint translates of [NONAMBIENT §6](NONAMBIENT.md). For every $k$ choose $1+2^{2k}$ scalars, indexed by $0$ and $(\eta,i)$ for $k$-bit words $\eta$ and $1\le i\le 2^k$. Normalize the scalar indexed by $0$ to $1$ by multiplying all the scalars on the **right** by its inverse. Write the other scalars as $u_{k,\eta,i}$. The property needed is that for each fixed finite $B$-independent list $c_\nu$ in $K$, the joint list
$$
                (c_\nu)_\nu,\qquad(c_\nu u_{k,\eta,i})_{\nu,\eta,i}
$$
is $B$-independent for all sufficiently large $k$. The normalization preserves this property as a right multiplication of the whole list by a nonzero element.

For every infinite binary sequence $\alpha$ put
$$
             w_{\alpha,z}=\sum_k\sum_{i=1}^{2^k}
                       u_{k,\alpha|_k,i} b_{ki}\in z C_1 p .
$$
Each inner sum factors through $q_k$, so the series converges in operator rank. We claim that for finitely many distinct indices,
$$
       \sum_\alpha s_\alpha w_{\alpha,z}\in zSp
                 \quad\Longrightarrow\quad z s_\alpha=0
                            \text{ for every }\alpha.              \tag{7}
$$
Indeed write the left coefficients and the element of $zSp$ on the right in a common finite $B$-independent list $c_\nu$, with corresponding old coefficients $a_{\alpha\nu},a_\nu$. Multiply the equation on the right by $q_k$. This extracts exactly the $k$-th block and gives
$$
       \sum_{\alpha,\nu,i} a_{\alpha\nu} b_{ki}\otimes
                               c_\nu u_{k,\alpha|_k,i}
                   =\sum_\nu a_\nu q_k\otimes c_\nu
                  \quad\text{in }S.
$$
Here we use the faithful embedding $S\subseteq C_1$. For large $k$ the prefixes are distinct and the joint independence applies, so every $a_{\alpha\nu} b_{ki}=0$. Their image tests imply $a_{\alpha\nu}z=0$, proving (7).

Paste these vectors across the central partition in their indicated coordinates to give $w_\alpha\in N$. The rank of a tail is bounded by the measure of the unused events, so this pasting converges. Applying (7) on each piece shows
$$
       \sum_\alpha s_\alpha w_\alpha\in F
                   \quad\Longrightarrow\quad s_\alpha=0\quad
                             \text{for every }\alpha.
$$
Thus they generate a free submodule disjoint from $F$. It is also disjoint from $H$, because a nonzero intersection with $H$ would meet its essential submodule $F$ nontrivially. This proves the free family assertion in $N/H$.

For clarity $N$ is injective and nonsingular over $S$. Its complete interpretation of $D_1$ has literal intersections and coset solutions by [MODULES](MODULES.md) and [COMPLETE](COMPLETE.md). The row-kernel proof of [INJECTIVE §6](INJECTIVE.md) now gives injectivity and nonsingularity by the old transversality argument there. Its size is at most $\mathfrak c$, by the metric completion of $H$. Since $H$ is injective the inclusion splits over $S$, so $N/H$ is also injective and nonsingular. Its continuum free copies identify it with $E_S(S^{(\mathfrak c)})$ by the same envelope argument. Explicitly, extend those copies to a maximal independent family of $Sp$ summands, which is essential by nonsingularity. The at most continuum extra summands are absorbed by the continuum free copies using $S=Sp\oplus S(1-p)$ and countable shifts. This proves (1).

In particular the topology of $d_h$ is strictly weaker than the old topology for every such $H$ at infinite degree. Otherwise the translation-invariant metrics would have the same Cauchy sequences, contrary to (1).

## 5. Which completions act on the original vectors?

Every interpretation of $D_1$ on $H$ extending the finite data has literal meets and is complete for its own enlarged support metric by [NONAMBIENT §4](NONAMBIENT.md). That metric is bounded above by $d_h$. Hence the identity on vectors extends to a surjective $C_1$-linear map
$$
                       N\longrightarrow H_{\rm enlarged}.
$$
Indeed it commutes with $C_0$ by the finite tests and thus with $C_1$ by continuity and rank density. Its kernel $J$ is a closed $C_1$-submodule and $N=H\oplus J$ as $S$-modules.

Conversely every such $J$ gives an interpretation on $H$. The quotient $N/J$ is complete and separated for its quotient metric, which equals its module rank metric. To see the equality, any lift bounds the size of a class above. Conversely if $a\in C_1$ fixes the class of $x$, then $ax$ is a lift of size at most $\ell_1(a)$. Completeness follows by lifting a rapidly Cauchy subsequence with summable successive differences. The quotient is faithful over $A$ by its identification with $H$. Hence it is faithful over $C_1$ as well. For $0\ne c\in C_1$ an old $b$ takes the image of $c$ onto some nonzero old summand $pW$ by transversality. Then $p=bcv$ for a suitable $v\in C_1$ by splitting this surjection. Thus $c$ cannot annihilate the quotient. The module theorem now interprets $D_1$ on the quotient. Under the identification with $H$, the actions of $C_0$ agree by the original inclusion $H\subseteq N$ and the quotient map. Consequently all finite terms agree. The two constructions are inverse by density of $H$ in $N$.

This parametrizes the actual interpretations on the fixed vectors by closed $C_1$-submodules complementary to $H$ over $S$. At infinite degree every such kernel is itself the reference $S$-module by (1). In particular even in the reference class **no enlarged interpretation on the same vectors has its support metric equal to $d_h$**. By the classification an interpretation exists at infinite degree exactly for that class.

## 6. Which symmetries extend?

Every $S$-automorphism of $H$ extends uniquely to a $C_1$-automorphism of $N$ by Section 1 and continuity. Its image in $\operatorname{Aut}_{C_1}(N)$ is precisely the stabilizer of $H$ as a set. We show that this subgroup is dense for pointwise convergence in the enlarged support metric on $N$, and is proper exactly at infinite degree.

Take a $C_1$-automorphism $u$ of $N$. It is isometric on tuples by the support test. To approximate it on finitely many vectors, it suffices by density and contractivity to approximate its values on a finite list of generators $g_i$, $i\in I_0$, to arbitrary accuracy. Indeed the vectors can first be approximated by $C_0$ matrices applied to a list of generators. Write $P_0=\operatorname{diag}(p_i)_{i\in I_0}$. Approximate the tuple $(u g_i)_{i\in I_0}$ within $\epsilon$ by a tuple $y$ in $C_0 F$, and replace $y$ by $P_0 y$ to impose $P_0y=y$ without increasing the error. Enlarge $I_0$ to a finite index set $J$ containing all its coordinates. With $P=\operatorname{diag}(p_j)_{j\in J}$ write $y=Dg_J$ where $D=P_0DP$ over $C_0$. The image $Q$ of $D$ has rank at least $\ell(P_0)-\epsilon$ by (4).

Work on the finite labels in the reference. Split $\operatorname{im}P$ into the kernel of $D$ there and a complement on which $D$ maps isomorphically to $Q$. The kernel has the same profile as the sum of a relative complement of $Q$ inside $\operatorname{im} P_0$ and the remaining coordinates $\operatorname{im} P_{J\setminus I_0}$. Finite labels of equal profiles admit a finite-graph isomorphism. Indeed [NONAMBIENT §3](NONAMBIENT.md) maps each to an old label of matching profile by an old matrix restricted to the finite label, and the inverse graph is finite. Match the kernel to that sum and preserve the map $D$ on its chosen complement, placing its outputs in the $I_0$ slots. This produces a matrix $B=PBP$ invertible in the corner over $C_0$, whose $I_0$ output rows differ from $D$ by rank at most $\ell(P_0)-r(Q)\le\epsilon$.

Right multiplication of coordinate rows by $B$ on this block and the identity elsewhere defines an automorphism of $C_0 F$ over $C_0$. It extends to an $S$-automorphism of $H$. Extend it and its inverse separately by injectivity. Their composites agree with the identity on the essential submodule $F$ and hence everywhere by nonsingularity. The extended automorphism on $N$ takes the $I_0$ generator list within $2\epsilon$ of the prescribed list by (4). This proves density.

For properness at infinite degree, choose one $p_i=p$ and an event $z$ where its local rank is bounded below by a positive constant. Inside $zp$ choose orthogonal old idempotents $e,f$ of the same constant positive rank on $z$. Repeat the coding in Section 4, this time taking the $q_k$ inside $f$ with profiles $2^{-k}h_f$ and mapping each onto one of $2^k$ equal parts of $eW$. For a single infinite word this gives a nonzero $d\in e C_1 f$ with
$$
                            s d\in Sp\quad\Longrightarrow\quad se=0
                                  \quad(s\in S).
$$
The proof is (7), with the images of the $b_{ki}$ now spanning $eW$. Thus $Sd$ in this one coordinate meets $F$ trivially and so also meets $H$ trivially. As $d^2=0$, right multiplication by $p+d$ on this coordinate has inverse given by $p-d$ and extends to a $C_1$-automorphism of $N$. It takes $g_i$ outside $H$. Finite degree gives equality of groups since $H=N$. This proves the assertion.
