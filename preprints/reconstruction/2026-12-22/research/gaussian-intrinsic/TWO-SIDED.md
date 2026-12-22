# Two maximal quotient rings of the finite graph algebra

**Graviterra · Gaussian flags and reconstruction · Written proofs**

Use the hypotheses and notation of [QUOTIENT](QUOTIENT.md). Thus $D_0$ uses finite constructions with old labels and the named graphs of a right amenable division ring $K$ over central $B$ of size at most continuum. The larger diagram is its rank completion $D_1$. Write $A$ for the old graph algebra, $S=A\otimes_B K$, $P$ for the finite graph algebra and $C$ for the completed graph algebra. Operators act on the reference $W$ from the left. Define two families inside $D_1$,
$$
 D_\cap=\{\text{arbitrary meets of finite labels}\},
 \qquad D_\vee=\{\text{arbitrary joins of finite labels}\}.
$$
All joins here are taken in the completed diagram. Write $Q_l,Q_r$ for the respective algebras of total graphs. Then
$$
 \boxed{\begin{aligned}
 Q^l_{\max}(P)&=Q_l,& Q^r_{\max}(P)&=Q_r,\\
 Q^r_{\max}(Q_l)&=C,& Q^l_{\max}(Q_r)&=C.
 \end{aligned}}                                                     \tag{1}
$$
The first identity is in QUOTIENT. Iterating opposite maximal quotients to obtain a rank completion is a classical theorem of [Shigeru Kobayashi, *Completions and maximal quotient rings over regular rings*, Theorem 1](https://ir.library.osaka-u.ac.jp/repo/ouka/all/10640/ojm26_01_11.pdf#page=3). Here we give the concrete descriptions by joins, meets and ranks, including a direct proof of the iteration in this setting.

If $K$ is also left amenable over $B$, then $Q^r_{\max}(S)=Q_r$. This includes every commutative field under consideration. For the shear $K=B(t)$ we also have $Q^r_{\max}(A[t])=Q_r$. Under the two amenability hypotheses and $[K:B]=\infty$ the two quotients are **incomparable inside $C$**. In particular for the shear
$$
               P\subsetneq Q_l\cap Q_r,\qquad
               Q_l\nsubseteq Q_r,\qquad Q_r\nsubseteq Q_l .
$$
The direction $Q_r\nsubseteq Q_l$ only needs right amenability and infinite degree.

## 1. Essential ideals in the regular graph rings

Let $R$ be the graph algebra of $\mathcal D=D_0,D_\cap$ or $D_\vee$. The last two families consist of the decreasing or increasing rank limits of finite labels, respectively. This follows by taking finite subfamilies with ranks approaching the infimum or supremum, then taking cumulative meets or joins. Finite label operations preserve both families by monotonicity and rank continuity. Every label has an old complement by [old transversality](NONAMBIENT.md#3-exact-transversality-by-old-maps). Thus labels in $\mathcal D$ are precisely images of idempotent matrices over $R$, by projecting along old complements. Each rectangular matrix $M$ over $R$ has a generalized inverse $M^-$ over $R$, by restricting to a complement of the kernel and extending the inverse by zero on a complement of the image. We take $MM^-M=M$ and $M^-MM^-=M^-$. All three algebras are rank dense in $C$ by [finite graph density](COMPLETION-MAP.md#1-the-algebra-of-finite-graphs-is-dense).

For a right ideal $I$ and a left ideal $J$ one has
$$
 \begin{aligned}
 I\text{ essential}&\iff \bigvee_{a\in I}\operatorname{im}a=W
       \iff I\text{ rank dense in }R,\\
 J\text{ essential}&\iff \bigwedge_{a\in J}\ker a=0
       \iff J\text{ rank dense in }R .
 \end{aligned}                                                     \tag{2}
$$
If the join of images is proper, projection $p$ onto a nonzero old complement gives $pR$ disjoint from $I$. If the common kernel $L$ is nonzero, take an old $b$ mapping $L$ onto a nonzero old summand with $\operatorname{im}b=bL$, using transversality and projection. Then $Rb$ is disjoint from $J$.

If the join is full, choose a finite row $M$ of members of $I$ with rank close to one. Then $e=MM^-\in I$ is idempotent with $r(1-e)$ small. For the common kernel condition use a finite column from $J$ and $e=M^-M\in J$ instead. In both cases we have density by multiplication. Conversely density gives elements of rank tending to one, hence the indicated join and meet. 

For a nonzero $b\in R$ and $e$ as above with $r(e)>1-r(b)$, the intersection $\operatorname{im}e\cap\operatorname{im}b$ is nonzero. A projection $p$ onto it belongs to $eR\cap bR$ since $p=ep=bb^-p$. For the left side take $p$ with kernel $\ker e+\ker b$, which is proper by the same rank bound. Then $p=pe=pb^-b$. This proves essentiality and (2). In particular $C$ is nonsingular over $R$ on each side, by multiplication and rank continuity.

## 2. Computing the quotients

Every right $R$-linear $f:I\to R$ on an essential right ideal satisfies $r(f(a))\le r(a)$, since $a=a(a^-a)$ and $r(a^-a)=r(a)$. It extends to a continuous additive map on $C$ by (2), given by left multiplication by its value $c$ at one. Indeed the extended map is right $R$-linear and $R$ is dense. The left ideal argument is identical with reversed multiplication. Thus maximal right and left quotients correspond, respectively, to
$$
 \{c\in C:\{a\in R:ca\in R\}\text{ essential}\},\qquad
 \{c\in C:\{a\in R:ac\in R\}\text{ essential}\}.
$$
These are the standard maps on essential ideals, unique by density, with composition on the common domains as in QUOTIENT.

For the right side this is equivalent to $\Gamma_c$ being a join of labels from $\mathcal D$ contained in it. Indeed idempotents $e$ in the right denominator ideal of ranks approaching one give subgraphs $(e,ce)W$ of those ranks. Conversely any such subgraph in $\mathcal D$ yields an idempotent $e$ onto its domain with $ce\in R$, by projection along an old complement. Finite sums of the subgraphs allow ranks approaching one, as required. For the left side the condition is that $\Gamma_c$ be a meet of labels from $\mathcal D$. Every such label is a kernel of a matrix over $R$. All rows over $R$ killing $\Gamma_c$ have form $(-ac,a)$, so their common kernel equals the graph just when the common vertical kernel is zero. Apply (2).

For $R=P$ these descriptions give the first line of (1). To iterate, take any $L\in D_1$ and $L_j\in D_0$ with $\rho(L_j,L)<2^{-j}$. The meets $M_n=\bigwedge_{j\ge n}L_j$ lie below $L$ by rank continuity and $r(L)-r(M_n)\le\sum_{j\ge n}2^{-j}$ by subadditivity of codimension in $L$. Dually the joins $J_n=\bigvee_{j\ge n}L_j$ lie above $L$ with the same bound on their excess. Thus
$$
                     L=\bigvee_n M_n=\bigwedge_n J_n .
$$
The quotient descriptions now give the second line of (1). They also give $Q^l_{\max}(Q_l)=Q_l$ and $Q^r_{\max}(Q_r)=Q_r$. These rings are self-injective on their indicated sides. Indeed any map on a one-sided ideal extends by zero on a maximal disjoint ideal of that side to an essential ideal. The computation just given represents the extension by multiplication in the ring itself, so the ideal extension criterion applies.


## 3. The tensor algebra and polynomial ring on the right

Assume also left amenability. For every finite coefficient list $c$ choose nonzero finite-dimensional $B$-spaces $V\subseteq V'\subseteq K$ with $cV\subseteq V'$ and dimension ratio arbitrarily close to one. We claim that every nonzero finite label contains the nonzero image of a column over $S$. Write it as $F(\ker M)$ for matrices over $S$ as in [the finite coefficient presentation](NONAMBIENT.md#1-finite-coefficient-spaces).

Replace each coefficient $ac$ in either matrix by $a$ times **ordinary left multiplication** by $c$ from $V$ to $V'$, giving old matrices $\widetilde F,\widetilde M$. Then
$$
 \lim \frac{r(\widetilde F|_{\ker\widetilde M})}{\dim_B V'}
                       =r(F|_{\ker M}) .
$$
Here the limit is directed by enlarging coefficient lists and sending the excess ratio to zero. To check this, project $K$ onto $V'$ and compress left multiplication to $V'$. The compressed maps multiply correctly on $V$ whenever the right factor is listed. They are additive and act exactly by the prescribed $B$-scalars. Thus any ultralimit refining these choices gives a ranked extension by the [rank-limit construction](SCALAR-MODULES.md#2-the-reference-and-the-module-criterion), using left multiplication in place of the transposed right multiplication there. Repeated old labels are preserved by the nonzero coefficient operators, including their inverses in the limit. Right amenability now determines all the resulting ranks uniquely by the cited finite coefficient formula. Restricting the input blocks from $V'$ to $V$ costs at most the input arity times the relative codimension in normalized rank. Apply this to $M$ and the stacked matrix of $M,F$ and subtract. This proves the limit since every refining ultralimit agrees.

Consequently the old readout is nonzero for some choice. A column of an old projection onto $\ker\widetilde M$ survives $\widetilde F$. Replacing its coefficient blocks by their linear combinations with the chosen basis of $V$ gives a column $z$ over $S$ with $Mz=0$ and $Fz\ne0$. This proves the claim by faithfulness of the tensor representation. In the shear case every such image can also be obtained with a polynomial column by clearing denominators. One can instead use the explicit polynomial length bound in [COEFFICIENT-EXTREMA §1](COEFFICIENT-EXTREMA.md#1-the-inequalities).

Let $R=S$, or $R=A[t]$ for the shear. Every finite label is the **join** of the images of $R$-columns it contains. Otherwise intersect that label with an old complement to the join. The resulting nonzero finite label contradicts the claim. It follows for a right ideal $I$ of $R$ that
$$
             I\text{ essential}\iff\bigvee_{a\in I}\operatorname{im}a=W.
$$
Necessity is as before. For sufficiency suppose $I\cap bR=0$ with $b\ne0$. If the image of a finite row $M$ from $I$ meets the image of $b$ nontrivially, the finite label $\ker(M,-b)$ has nonzero readout $(z,w)\mapsto Mz=bw$. The column claim gives a nonzero element of $I\cap bR$. Hence all the row images have rank at most $1-r(b)$, proving sufficiency. In particular $C$ is nonsingular over $R$ on the right.

For a right-linear map $f:I\to R$ on an essential ideal and any such row $M$, apply $f$ entrywise. Then $\ker M\subseteq\ker f(M)$ since all the $R$-columns of the first kernel lie in the second. Thus $\binom M{f(M)}W^m$, for $m$ entries of $M$, is a finite graph on $\operatorname{im}M$. These graphs are directed under concatenation. Their join in $D_1$ projects onto $W$ and has zero vertical kernel by rank continuity, hence is $\Gamma_c$ for a unique $c\in Q_r$. It satisfies $f(a)=ca$ on $I$. Conversely if $c\in Q_r$, the finite subgraphs below $\Gamma_c$ are joins of column images over $R$, all of the form $\binom a{ca}W$ with $a,ca\in R$. Projection shows that the denominator ideal of $c$ has full image join. This proves $Q^r_{\max}(R)=Q_r$.


## 4. Separating the two quotients

Suppose $[K:B]=\infty$. We first construct $k_{ji}\in K$, $j\ge1$, $1\le i\le2^j$, such that for every finite-dimensional $B$-subspace $U$ of $K$, for all sufficiently large $j$ the sums
$$
                   U+\sum_i U k_{ji},\qquad
                   U+\sum_i k_{ji} U
$$
are both direct. For the shear one may take $k_{ji}=t^{ji}$, by clearing denominators.

For the general construction choose a countably generated division subring $F$ over $B$ of infinite $B$-dimension, by adjoining a countable independent list. It has countable dimension since $B$ is countable and all expressions are finite. Exhaust $F$ by finite-dimensional subspaces $U_j$ increasing with $j$. For row $j$ choose the entries successively, keeping both displayed directness conditions for $U_j$. Here is the step. Given finite-dimensional $U_0,Y\subset F$ with $U_0=U_j$ and $Y$ the sum so far on the right-translate side, there exists $k$ making $u\mapsto uk\bmod Y$ injective on $U_0$. Otherwise choose $k_0$ giving maximum rank and a nonzero $u$ in its kernel. For every $x\in F$ one would have
$$
                             ux\in Y+U_0 k_0.
$$
Indeed if this failed, take a list of inputs whose images at $k_0$ form a basis of the image modulo $Y$, then append $u$. Their images at $k_0+\lambda x$ have a nonzero exterior product polynomial, by the linear coefficient in $\lambda$. Since $B$ is infinite this contradicts maximality. But $uF=F$ cannot fit into the finite-dimensional sum. The same argument gives a successful choice on the left-translate side. A line joining the two successful choices has both properties off a finite set of parameters, by the same polynomial argument. This completes the construction in $F$. To pass to $K$, expand a finite basis of $U$ in a right $F$-basis of $K$ for the right translates, and a left $F$-basis for the left translates. All the finitely many coefficients eventually lie in $U_j$, proving both claims.

Choose pairwise orthogonal old projections $q_j$ of constant local rank $2^{-j}$ with ranges exhausting the identity in rank. For each $j$ use another old decomposition $1=\sum_{i=1}^{2^j}p_{ji}$ into equal summands and old partial isomorphisms
$$
 b_{ji}=p_{ji}b_{ji}q_j,\quad d_{ji}=q_jd_{ji}p_{ji},\qquad
 b_{ji}d_{ji}=p_{ji},\quad d_{ji}b_{ji}=q_j .
$$
These exist by [old rank selection and comparison](COMPLEMENTS.md#5-passing-to-the-whole-chamber). Put
$$
               c=\sum_{j\ge1}\sum_i k_{ji}b_{ji},\qquad
               d=\sum_{j\ge1}\sum_i k_{ji}d_{ji}.
$$
In the first series the inner sum factors through $q_j$, in the second it lands in $q_jW$. Hence both series converge in rank. Put $e_N=\sum_{j\le N}q_j$. Then $ce_N,e_Nd\in S$. The restrictions of $c$ to $e_NW$ exhibit its graph as a join of finite labels, and the equations $e_N y=(e_Nd)x$ exhibit the graph of $d$ as a meet. Thus $c\in Q_r$ and $d\in Q_l$.

Suppose $a+bc=0$ with $a,b\in S$. Multiplying on the right by $q_j$ gives
$$
                     a q_j+\sum_i b k_{ji}b_{ji}=0 .
$$
Take $U$ containing the scalar coefficients of $a,b$ in their tensor expansions. For large $j$ right-translate directness and faithfulness force $b k_{ji}b_{ji}=0$ for each $i$. Since $b_{ji}$ commutes with $k_{ji}$, this gives $b b_{ji}=0$. The images for this $j$ span the whole space, so $b=0$ and $a=0$. The row-kernel theorem implies that the only intersection label containing $\Gamma_c$ is the entire binary space. In particular $c\notin Q_l$. Up to here no left amenability was used.

Suppose $da=b$ with $a,b\in S$. Multiplying on the left by $q_j$ gives
$$
                       q_j b=\sum_i k_{ji}d_{ji}a .
$$
Left-translate directness gives $d_{ji}a=0$ for each $i$ in a sufficiently large row, hence $p_{ji}a=0$ for all $i$ and $a=b=0$. Under left amenability Section 3 now shows that $\Gamma_d$ contains no nonzero finite label. Thus $d\notin Q_r$.

Finally in the shear case let $z_j$ be the projections for a countable partition into positive old central events. The operator acting by $t^j$ on $z_jW$ belongs to $Q_l\cap Q_r$ by the same restriction and equation arguments with $e_N=\sum_{j\le N}z_j$. It lies outside $P$ by [the exact degree criterion](DEGREE.md#5-exact-separation-between-three-coefficient-rings).

In particular for the shear $Q_l$ is directly finite and left self-injective but fails right self-injectivity, and $Q_r$ gives the reverse behavior. Direct finiteness follows from ranks in $C$. Failure on the opposite side follows from (1), since a self-injective ring would already exhaust the corresponding maximal quotient. Such one-sided self-injectivity phenomena for regular rings have classical precedents, as discussed by [Kobayashi after Theorem 1](https://ir.library.osaka-u.ac.jp/repo/ouka/all/10640/ojm26_01_11.pdf#page=4).


## 5. Exterior adjoints in the shear diagram

For the actual shear there is a short geometric proof that the two sides are exchanged. By [DUALITY §1](DUALITY.md#1-a-duality-on-the-actual-gaussian-labels), the exterior annihilator is a rank isometry interchanging meets and joins, preserving old labels as a family and taking the shear graph to a rational coordinate transform of the inverse shear graph. Hence it preserves $D_0$ as a family and exchanges $D_\cap$ with $D_\vee$. Since the adjoint graph is a rational coordinate transform of the annihilator of a graph, we obtain
$$
                   Q_l^*=Q_r,\qquad Q_r^*=Q_l .
$$
Thus $Q_l\cap Q_r$ is the largest subring of $Q_l$ stable under this adjoint. For example the adjoint of the operator $c$ in Section 4 belongs to $Q_l$ and its graph contains no nonzero finite subgraph. Such a subgraph would yield by annihilation a proper finite label containing $\Gamma_c$ after applying the inverse coordinate rules.

In the terminology of [QUOTIENT-MODELS §5](QUOTIENT-MODELS.md#5-the-full-completed-ring-from-partial-operators), $Q_l\cap Q_r$ consists exactly of the closed densely defined equivariant operators whose domain and whose exterior adjoint's domain are both full. Here adjoint means transport through (3) of that note, using the exterior duality on labels. No vector-space pairing on an arbitrary envelope is needed.

