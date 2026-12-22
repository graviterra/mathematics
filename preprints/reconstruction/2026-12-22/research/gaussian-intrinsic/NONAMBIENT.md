# Conjugating a generic operator without an arithmetic graph

**Graviterra · Gaussian flags and reconstruction · Written proofs**

Use the notation of CONJUGACY.md. Thus $D$ is the complete old diagram, $A$ its distinguished operator algebra and $B\subseteq\mathbb Q_2$ its countable field of constant coefficients. A ranked extension in this note has complete label sorts and the strict rank axioms, with the specified old labels interpreted on the same space. The old realization is faithful, has literal meets and is complete in its least-support metric. We assume **neither** literal meets **nor** vector completeness initially for the enlarged predicates.

**Single operator.** On the original space let $T$ preserve every old label by inclusion and have a graph in **some** ranked extension. Then
$$
    \boxed{\quad T\sim_{G_D} U
       \quad\Longleftrightarrow\quad
       P(T)\text{ is injective for all }0\ne P\in B[t].\quad}       \tag{1}
$$
Here $U$ is the original shear. One can instead use any of the equivalent spectral or generic-rank tests of CONJUGACY.md. For an arbitrary old endomorphism, the additional condition that a ranked extension with its graph exists is necessary as well, by transporting the arithmetic extension. Injectivity alone for the polynomials does not suffice without ranked extendibility, as shown at the end.

**Simultaneous version.** Let $K$ be a commutative field extending $B$ and let two actions by distinguished graphs in possibly different ranked extensions induce the prescribed constant action of $B$. Require every nonzero element to preserve the old labels setwise. On the original old space the two actions are conjugate **element by element** by one member of $G_D$. The proof also covers **any right amenable division ring $K$ over central $B$**. Right amenability here means that for each finite list of coefficients $c$ there are finite-dimensional nonzero $B$-spaces $W\subseteq W'\subseteq K$ with $Wc\subseteq W'$ and $\dim W'/\dim W$ arbitrarily close to one. Commutative fields satisfy this by taking spans of monomials of bounded total degree and using polynomial growth.

For infinite degree over $B$ the proof works between any two faithful old complete realizations of cardinality at most continuum. The conjugacy is required to match the old predicates and the named new operators. It need not match the vector interpretations of all rank limits in the enlarged diagrams. The distinction is essential to the argument.

Write $D_0$ for finite constructions with **arbitrary old labels** and named elements of $K$, and $D_1$ for their rank completion inside the chosen extension. It is enough to work with $D_1$. A central event is always an old chamber event, acting by the corresponding projection $z$. Such projections commute with $K$ by preservation of old graphs. They split every member of $D_1$ by finite operations and rank continuity. The profile $h_P$ of any enlarged label is characterized by
$$
            r(zP)=\int_z h_P\,d\mu,\qquad 0\le h_P\le n
                            \quad(P\text{ of arity }n).
$$
Indeed $r(zP)$ is additive and bounded by $n\mu(z)$, so defines an absolutely continuous measure. Profiles are additive on direct sums and rank-nullity holds locally by applying $z$. The integral of $|h_P-h_Q|$ is bounded by rank distance.

## 1. Finite coefficient spaces

Every $P\in D_0$ can be written
$$
                    P=F(\ker C),\quad C:V^a\to V^b,\quad
                    F:V^a\to V^n,                                \tag{2}
$$
where the matrices have entries finite sums of $ac$ with $a\in A,c\in K$. Indeed express old predicates by idempotent equations, add witnesses and record all conditions by linear equations. We also permit general readout matrices $F$.

Choose $W,W'$ for all occurring coefficients, writing $s=\dim_B W$, $s'=\dim_B W'$. For a matrix $L$ as above write $\widehat L$ for the old matrix replacing each $ac$ by $a$ times the transpose of right multiplication $W\to W'$ by $c$. Then
$$
              s\,r(L)\le r(\widehat L)\le s'\,r(L).                \tag{3}
$$
This is VARIABLE.md §§1–2 with old coefficients allowed directly. Indeed for bases of the chosen spaces write $H_W(v)=(w_i v)_i$. Then $\widehat L H_{W'}(v)=H_W(Lv)$ since old coefficients commute with $K$. The independent-list bound there says that any old label containing $H_W(Y)$ has rank at least $s\,r(Y)$ for any enlarged $Y$. Apply it to the image and kernel of $\widehat L$. It also applies on any old central event by restriction. Formula (3) determines ranks of all such matrices by amenability and thus every rank and distance on $D_0$ by subtraction of kernel ranks in (2). Consequently the two abstract $D_1$ diagrams are canonically identified.

Let $\widehat P=\widehat F(\ker\widehat C)$. We have
$$
 H_W(P)\subseteq\widehat P,\qquad
       |r(\widehat P)-s\,r(P)|\le a(s'-s).                        \tag{4}
$$
Use the intertwining identity for inclusion, and (3) for the stacked matrix and for $C$ separately, subtracting their ranks. On a central event the error is at most $a(s'-s)\mu(z)$, by the same proof. In particular the same bound $a(s'-s)$ holds pointwise for $|h_{\widehat P}-s h_P|$. With exactly the same spaces and matrices, the presentation for $P+dP$ using two lists of witnesses and $d\in M_n(A)$ transfers to $\widehat P+d\widehat P$. Its error bound is $2a(s'-s)$ uniformly in $d$.

## 2. Old operators have no new invariant unary summands

Suppose $J\in (D_1)_1$ and $aJ\subseteq J$ for all $a\in A$. We show $J$ is an old central event. For $\epsilon>0$ take $P\in D_0$ of distance below $\epsilon$ from $J$, then choose $W,W'$ so $a(s'-s)<\epsilon s$ in (4), with $a$ the input arity. Write $L=\widehat P\in D_s$. Since $P+dP$ has distance at most $2\epsilon$ from $J$ for each $d\in A$, (4) gives
$$
            \sup_{d\in A}\big(r(L+dL)-r(L)\big)\le6\epsilon s.      \tag{5}
$$
Here $d$ acts diagonally on the $s$ slots.

There is an old label $Y\in D_s$ invariant under this diagonal $A$ and with $\rho(Y,L)\le12\epsilon s$. To see this, minimize on $D_s$ the function
$$
             r(X)+2g(X),\qquad
           g(X)=\sup_{d\in A}\big(r(X+dL)-r(X)\big).
$$
As in COMPLEMENTS.md §§2–3 the supremum can be approached simultaneously for finitely many $X$ by taking rational pencils between finitely many candidate maps. The pencil maps are the restrictions to $L$ followed by passage to the respective quotients. This proves submodularity of $g$ by simultaneous approximation for a sum and an intersection. It is continuous by the uniform rank bound for changing $X$. A largest minimizer exists by the summable near-minimizer argument there. It is fixed by every unit of $A$, since the function is unchanged by those transformations. Every old operator is a sum of units, so the minimizer $Y$ is invariant under all of $A$. The objective at $Y$ is at least $r(L)+\rho(Y,L)$ by using $d=1$. Its value at $L$ gives the claimed estimate.

By GAP.md §2 and ALGEBRAIC.md §2, $Y$ is a measurable pasting of $B$-coefficient subspaces. On a piece where the coefficient subspace has dimension $k$, use a full-row-rank matrix over $B$ with that kernel. It maps $L$ onto an old label containing the list of $s-k$ independent combinations of the $w_i$ applied to $P$, by (4). The independent-list bound implies
$$
          \int_X (s-h_Y)h_P\,d\mu
                   \le r(L+Y)-r(Y)\le12\epsilon s .               \tag{6}
$$
For this display $X$ denotes the chamber. The inequality follows by summing over the countably many coefficient subspaces. By (4) and the distance estimates, $h_Y/s$ and $h_P$ both tend in $L^1$ to $h_J$. After division by $s$, (6) gives $\int(1-h_J)h_J=0$. Hence $h_J$ is zero or one almost everywhere. Restricting to these two central events and using strictness gives the assertion.

In any arity $n$, a label invariant under $M_n(A)$ is therefore a full central part of $V^n$. Indeed matrix units force it to be the product of $n$ copies of one invariant unary label.


## 3. Exact transversality by old maps

For $L,X\in(D_1)_n$, write $k=h_L$ and $x=h_X$. Then
$$
 \boxed{\quad
       \max_{d\in M_n(A)}\big[r(X+dL)-r(X)\big]
                  =\int\min(k,n-x)\,d\mu .\quad}                  \tag{7}
$$
The fact that the optimizing matrix can be taken **old** will matter. Here are the details of the adaptation of COMPLEMENTS.md §§2–4.

First form $g(X)$ as above with $d\in M_n(A)$ and fixed $L$. The same interpolation and largest-minimizer argument applies on $D_1$, since the maps on the indicated subquotients are distinguished in the enlargement. Minimize
$$
                      g(X)+\tfrac1n\int k x\,d\mu.
$$
The second term is continuous and modular by central restriction and it is invariant under the whole unit group of $M_n(A)$. The largest minimizer is invariant under all matrices by the finite-arity rank Fitting argument of DIVISIBILITY.md §1. By Section 2 it is a full central part. The value on every such part is $\int k$, using $d=1$ and central splitting. Thus
$$
                         g(X)\ge \tfrac1n\int k(n-x)\,d\mu.         \tag{8}
$$

For a candidate matrix $d$, let $R=X+dL$, $H=L\cap d^{-1}X$. The gain profile is $u=h_R-x$. Put $\delta=\min(k,n-x)-u\ge0$. Then $h_H=k-u\ge\delta$ and $n-h_R\ge\delta$. For each old $b$, the pencil rank-increase inequality of COMPLEMENTS.md §2 gives
$$
  \sup_{q\in\mathbb Q}r(X+(d+qb)L)\ge r(R)+r(R+bH)-r(R).
$$
Indeed it is the gain on the kernel $H$ into the remaining quotient by $R$. Taking the supremum over $b$ and using (8) shows the supremal rank exceeds the current one by at least $\int\delta^2/n\ge(\int\delta)^2/n$. Along a maximizing sequence the integrated deficit tends to zero. This proves the supremum assertion of (7).

To attain it, take an **old** projection $p$ of profile $\delta$ by COMPLEMENTS.md §5. Put $e=\int\delta$. If $e>0$, apply the supremum assertion first to $H,\ker p$, finding old $b$ with $r(pbH)>7e/8$. Apply it next to $pbH,R$, finding old $a$ with $r(R+apbH)-r(R)>3e/4$, since $h_{pbH}\le\delta\le n-h_R$. Some rational multiple of $apb$ then raises the rank by more than $e/2$. The change in operator rank is at most $e$. Repeat. The successive changes are summable, so the matrices converge in the complete **old** rank algebra. Rank continuity gives (7).

Two consequences are useful.

* Every enlarged $L$ has an old complement. Apply (7) with $X=L$ and source an old label of profile $n-h_L$. Its image under the optimizing old matrix is the desired complement, by rank-nullity.
* Every enlarged $L$ is isomorphic by an enlarged distinguished graph to an old label of the same profile. Choose an old projection $p$ of profile $h_L$ and apply (7) with $X=\ker p$. Then $pd$ on $L$ is such an isomorphism. Old labels of equal profile are isomorphic by COMPLEMENTS.md §5, so this is also the isomorphism criterion for any two enlarged labels.

## 4. The new supports and cosets are automatic

Every decreasing sequence $P_j$ of enlarged labels in a fixed arity is carried to a decreasing sequence of old labels by a **single enlarged distinguished automorphism**. Start at the full space $P_0$, write $P_\infty=\bigwedge_j P_j$, and split off the successive differences $R_j$ in $P_j=P_{j+1}\oplus R_j$. Choose an old decreasing sequence with the same profiles, using nested old rank selection and continuity. Match the two limiting pieces and the corresponding successive differences by Section 3.

For a finite cutoff $m$, combine the isomorphisms for $R_0,\ldots,R_{m-1}$ and $P_\infty$, completing to an isomorphism by matching the remaining complements of $P_\infty$ in $P_m$ and of the corresponding old pieces. Any two later choices agree on the first listed summands and $P_\infty$, so their operator rank distance is at most $r(P_m)-r(P_\infty)$. The inverses obey the same bound. Passing to the limit in the complete graph algebra gives an automorphism carrying every $P_j$ and $P_\infty$ to their specified old mates. This uses only rank limits of graphs and the identities for composition, not convergence on vectors.

Literal intersections and the countable coset intersection property for the old predicates now give both assertions for enlarged predicates by applying the automorphism to a decreasing sequence, after taking cumulative finite intersections. For a countable family of nonempty cosets with the finite intersection property the finite intersections are cosets of the appropriate decreasing directions. Arbitrary intersections of labels reduce to countable ones by maximizing the rank drop of finite intersections. Arbitrary coset families then follow by the direction-rank argument in CUTS.md §1. This also gives completeness of the enlarged support metric by COMPLETE.md §1.

For later use, write $C_1$ for the enlarged graph algebra. Every $D_1$ label is the image of an idempotent over $C_1$. In particular if $w$ has enlarged support $E=eV$ for an old idempotent $e$, then
$$
                       Rw=0\quad\Longrightarrow\quad Re=0        \tag{9}
$$
for every enlarged distinguished matrix $R$ with one input. Its kernel is a label containing $w$.

One can choose such a $w$ with $h_E>0$ almost everywhere. The enlarged supports of all vectors have full join by faithfulness. Choose countably many whose supports have full join by finite rank, so their positive-profile loci together cover the chamber up to null sets. Partition by the first such locus containing each point. On each piece carry the corresponding vector support to an old label of equal profile by Section 3 and apply this isomorphism to the vector. Distinguished maps carry supports to their images, by testing image and preimage. Paste the vectors and the old labels along the central partition. The vector pasting exists by coset intersection, and the support equality is checked on every piece. This proves the claim.


## 5. All finite predicates are intersections of row kernels

Let $R=A\otimes_B K$, with elements acting by multiplication of the commuting old and new operators. This action is faithful. Indeed $\sum_i a_i w_i=0$ for a $B$-independent list $w_i\in K$ would put $H_W(V)$ in the kernel of the old row $(a_i)$. The independent-list bound from Section 1 forces that kernel to be full, so every $a_i=0$.

For any matrix $M$ over $R$ with $b$ outputs,
$$
       \operatorname{im}M=
       \bigcap_{\substack{a\in R^{1\times b}\\aM=0}}\ker a.         \tag{10}
$$
Write $Y$ for the label on the right. Take $W,W'$ for $M$ as in Section 1. For an old row $c$ annihilating $\widehat M$, the row $a$ with $i$th entry $\sum_j c_{ij}\otimes w_j$ satisfies $aM=0$ by the coefficient expansion. Here $w_j$ is the chosen basis of $W$, and $c_{ij}$ acts on the $j$th copy of output slot $i$. Thus $c$ vanishes on $H_W(Y)$. The common kernel of old rows annihilating an old image is exactly the image, by projecting off that image. We obtain $H_W(Y)\subseteq\operatorname{im}\widehat M$. Therefore
$$
                      s\,r(Y)\le r(\widehat M)\le s'\,r(M).
$$
Let $s'/s$ tend to one and use strictness and the reverse inclusion. By (2), $y\in P$ is equivalent to $(0,y)\in\operatorname{im}\binom{C}{F}$. Applying (10) gives the assertion for every $P\in D_0$.

## 6. Continuum independent vectors for the finite tests

Assume $[K:B]=\infty$, with no size condition on the center. We show that the enlarged model $V$ contains a free $R$-submodule of rank $\mathfrak c$. By Section 5 every finite list of distinct generators is then in no proper $D_0$ label.

**A supply of disjoint coefficient spaces.** Choose a countable division subring $K_0\subseteq K$ containing $B$ and of infinite degree over $B$, by taking the division subring generated by a countable independent family. Exhaust it by increasing finite-dimensional $B$-spaces $W_k$. For each $k$ and any given positive integer $m_k$ there exist $z_{k,1},\ldots,z_{k,m_k}$ in $K_0$ with the right translates $W_kz_{k,j}$ in direct sum and each of dimension $\dim_B W_k$.

Here is the elementary inductive step. For a previously used finite-dimensional sum $F\le K_0$ choose $z\in K_0$ maximizing the rank of $w\mapsto wz\bmod F$ on $W_k$. If some nonzero $w$ is in its kernel, then $wz'\in F+W_k z$ for every $z'\in K_0$. Indeed otherwise the pencil $z+qz'$ has larger rank for some $q\in B$, by taking independent image columns for $z$ and the additional column for $w$. Their exterior product has nonzero linear coefficient. This is impossible since $wK_0=K_0$ and $F+W_kz$ is finite-dimensional.

Consequently, for any fixed finite $B$-independent list $c_1,\ldots,c_h$ in the whole $K$, the elements
$$
               c_\nu z_{k,j}\quad(1\le\nu\le h,\ 1\le j\le m_k)
                                                                  \tag{11}
$$
are jointly $B$-independent for all sufficiently large $k$. Expand the $c_\nu$ in a basis of $K$ as a **right** vector space over $K_0$. Eventually all their coordinates belong to $W_k$. A dependence projected to each coordinate then splits by $j$, and the original independence finishes the proof. No commutation among these elements of $K$ is required.

**Coding on old subspaces.** Choose $w$ whose enlarged support is the old label $E=eV$ of positive profile almost everywhere, as in Section 4. Let $F_k=\{h_E\ge2^{-k}\}$ for $k\ge1$, and put $n_k=2^{k+1}$ and $\delta_k=1/n_k$. Choose pairwise orthogonal old idempotents $q_k\le e$ of profiles $\delta_k1_{F_k}$. This is possible by successive splitting inside $e$, since on the part first entering $F_k$ the sum of the remaining $\delta_j$ is $2^{-k}$. For each $k$ choose old maps $s_{ki}=s_{ki}q_k$, $1\le i\le n_k$, mapping $q_kV$ isomorphically onto the parts of a partition of $z_{F_k}V$ into $n_k$ equal-profile old summands. Null pieces may be read as zero.

Take $m_k=2^k n_k$ and index the scalars in (11) by pairs $(b,i)$ consisting of a $k$-bit string and one of these $n_k$ positions. For each infinite binary string $\alpha$ put
$$
       u_\alpha=\sum_{k\ge1}\sum_{i=1}^{n_k}
                        z_{k,\alpha|_k,i}s_{ki}\in C_1,\qquad
       x_\alpha=u_\alpha w .                                     \tag{12}
$$
Each **inner sum as a whole** has operator rank at most $\delta_k$, since it factors through $q_k$. The graph sum therefore converges by rank completeness. Right multiplication by $q_k$ extracts exactly the corresponding block. No convergence in the old vector metric is asserted.

Suppose $\sum_j r_j x_{\alpha_j}=0$ with $r_j\in R$ and finitely many distinct indices. Write $r_j=\sum_{\nu=1}^h a_{j\nu}\otimes c_\nu$ with $a_{j\nu}\in A$ and the $c_\nu$ independent over $B$. By (9) the operator $\sum_j r_j u_{\alpha_j}e$ vanishes. Right multiply by $q_k$ and use (12) and the faithful representation of $R$. This gives
$$
             \sum_{j,\nu,i} a_{j\nu}s_{ki}\otimes
                              c_\nu z_{k,\alpha_j|_k,i}=0 .
$$
The prefixes are distinct for every sufficiently large $k$. By (11) all the old coefficients $a_{j\nu}s_{ki}$ vanish for such $k$. Their image tests together imply $a_{j\nu}z_{F_k}=0$ since the images of the $s_{ki}$ span that event. The events exhaust the chamber, so every $a_{j\nu}=0$. This proves the freeness assertion.

**Passing to the relevant directions.** Let $L$ be any nonzero unary **intersection of $D_0$ labels**. There are $\mathfrak c$ vectors $y_\alpha\in L$ with
$$
 (y_{\alpha_1},\ldots,y_{\alpha_s})\in P\quad\Longrightarrow\quad L^s\subseteq P
       \quad\text{for distinct indices and }P\in(D_0)_s.            \tag{13}
$$
Indeed use an old complement $O$ from Section 3, and project $x_\alpha$ onto $L$ along $O$ to obtain $y_\alpha$. The projection graph is given by output in $L$ and the difference of input and output in $O$, an intersection of finite labels. Pulling back $P$ along this projection gives another intersection of finite labels. To see this, express the pullback with output witnesses and project them off. Projection preserves decreasing rank limits by continuity and monotonicity, and any intersection is the meet of a decreasing sequence of finite intersections. All meets are literal by Section 4. Every finite label containing a list of the free $x_\alpha$ is full by Section 5, proving (13). The diagonal test gives distinctness.

The restriction to the displayed type of $L$ is intentional. These are precisely the directions needed for the extension argument, and for the full unary space itself (13) already follows from (12).

## 7. Finite field degree and the isomorphism

Suppose first $d=[K:B]<\infty$. Now $W=W'=K$ is allowed in (3), with a basis starting with $1$. We have $r(\widehat P)=d\,r(P)$ and $P$ is contained in the old coordinate projection of $\widehat P$ corresponding to $1$. The same holds for $P\in D_1$. Indeed $\widehat{\phantom{P}}$ scales distances by $d$ on the finite constructions. Use the block equations for two terms with output equality to compute the intersection, giving the intersection of the two transferred labels. The rank identity gives the distance assertion, including independence of the presentation. Extend by continuity, and the inclusion passes to the limit by continuity of intersection. Consequently the old support size of every vector is at most $d$ times its enlarged size, while the enlarged size is at most the old one.

In particular on the original model every nonzero old central restriction has density continuum also for the enlarged metric. The central idempotents for $C_1$ are precisely the old central event projections. Any central idempotent has image and kernel invariant under $A$, hence complementary old events by Section 2. Conversely all these projections split every enlarged label. By Section 3 every enlarged label is complemented, with comparison and splitting by precisely the same profiles as in the old case. The enlarged label sorts are separable since the old sorts are separable and $K$ is countable. Thus MODULES.md and the homogeneous argument of MULTIPLICITY.md §3 apply to $C_1$. Explicitly, split the complete enlarged module into cyclic coordinates. Every positive event has continuum many active coordinates by separability of each cyclic. Among unused coordinates a countable block can be selected with total profile at least one everywhere. Otherwise the essential supremum of truncated finite sums, exhausted by an increasing sequence, is below one on a positive part where every omitted coordinate must vanish. Repeat on fresh blocks for continuum many steps. Splitting by profile gives a free cyclic module in each block by aligning the profiles against the unit interval. Thus there are continuum many independent free generators. Applied to these generators, a distinguished projection onto an enlarged unary $L$ gives (13), even for $P\in D_1$. Indeed the original generator tuples have full support, since no nonzero row of $C_1$ kills them, and taking the projection maps the support onto $L^s$.

We now have (13) in both cases. Here is the precise lifting step. Use the back-and-forth of CONJUGACY.md §1 matching only memberships and nonmemberships in $D_0$. All its finite solvability tests are projections of finite systems and therefore belong to $D_0$. The solution of all positive conditions exists by Section 4, with direction $L$ an intersection of $D_0$ verticals and the same abstract direction in both models. For a negative condition with vertical containing $L$, a violation would transfer finite solvability with this extra condition back to the source, contradicting coset intersection there. Otherwise the candidates obtained by adding the vectors of (13) to one positive solution lose at most countably many indices per fixed tuple of old parameters. In detail, for finitely many distinct offenders with test labels $P_j$ and fixed parameter arity $p$, the finite construction
$$
          \exists a\in V^p,\ b\in V\quad
                         (a,b+t_j)\in P_j\quad(1\le j\le s)
$$
contains their list of perturbations, so contains $L^s$ by (13). Before projecting, restrict $t_j\in L$. Rank-nullity gives
$$
              \sum_j [r(L)-r(L\cap(P_j)_v)]\le p+1
$$
where the vertical directions are denoted by $(P_j)_v$. Each displayed deficit is positive, proving countability by grouping them above $1/n$. For fewer than continuum parameters the total number of excluded indices is still below continuum. Extend the partial match by one vector and alternate through both enumerations as in the cited proof.

This gives an isomorphism over every old label and every named graph, as claimed. For infinite degree over $B$ the argument gives no requirement that the interpretation of every member of $D_1$ be matched. The use of $D_0$ in (13) is deliberate.

## 8. Exact scope of the single-operator criterion

If $P(T)$ is injective for every nonzero $P\in B[t]$ and $T$ has a graph in a ranked extension, rank-nullity and strictness make all these polynomial evaluations units with distinguished inverses. They commute with $A$, so all nonzero members of the copy of $B(t)$ act setwise on the old labels. The simultaneous result applied to $B(t)$ and the original shear proves (1). Necessity holds by conjugacy since the coefficients are old and the shear satisfies the generic law. The implications from the unary and finite-rank tests are the same as in CONJUGACY.md §2, which use only the existence of a ranked extension in these directions.

There is a genuine obstruction for external operators. On the original old model $V\simeq\widehat{A^{(\mathfrak c)}}$, partition the free coordinates into continuum many countable blocks. On each use a $B$-basis of $B(t)$ and represent multiplication in this field by column-finite matrices over the old constants $B$. These maps are $A$-linear on the algebraic sum and extend contractively to its completion, preserving the field identities and inverses. For the operator $T$ of multiplication by $t$, every nonzero $P(T)$ is even bijective.

Nevertheless this $T$ cannot have a graph in a ranked extension. Otherwise the generic rank law would make $T-a$ bijective for every $a\in A$. Every such difference commutes with the coordinate projection onto the first countable block, so the same is true on this block. The latter is a faithful complete **separable** old realization. This contradicts the unary resolvent theorem UNARY.md. Thus even an invisible field action by pointwise bijections may fail the required ranked extendibility.

For a commutative family in a common ranked extension whose polynomial evaluations over $B$ are all zero or units, the kernel of the evaluation homomorphism on the polynomial ring is therefore a complete invariant of conjugacy on the original model. Equal kernels identify fraction fields and all the named elements, and conjugacy fixes the old constants. Section 9 handles the noncommuting shear and its cubing operator. INJECTIVE.md gives an intrinsic criterion for individual arbitrary operators, including an example with every finite shear rank but no ranked extension. The strengthening in EQUIVARIANT.md also treats prescribed frame actions.


## 9. The shear and its cubing operator can be matched together

Suppose $T,L$ are distinguished in a common ranked extension, both preserve all old labels setwise, $LTL^{-1}=T^3$ and every nonzero polynomial over $B$ acts injectively at $T$. Then on the original model one member of $G_D$ carries $(T,L)$ to the original pair, matching **all** their rational difference operators as well. One can equivalently assume the field and cubing hypotheses of DIFFERENCE.md §1 for $\mathbb Q(T)$, with $T$ transcendental in that field. The distinct conjugates then imply the generic rank law by SPECIALIZATION.md, giving the polynomial condition over $B$.

Indeed DIFFERENCE.md §§1–3, with constant field $B$ fixed by $L$, give a distinguished copy of
$$
 K=\operatorname{Frac}\left(
       \left(\bigcup_{j\ge0} B(t^{1/3^j})\right)[u;\alpha]\right),
          \qquad \alpha(t)=t^3,\quad u t=t^3 u .
$$
It remains to check right amenability. For any finite list of its elements $c$, including $1$, take a single nonzero right denominator $b$ so that every listed $c$ satisfies
$$
                  cb\in R=\operatorname{span}_B
                     \{t^r u^a:r\in\mathbb Z[1/3],\ a\ge0\}.
$$
To see this, first clear the finitely many skew denominators by the common-right-multiple argument of DIFFERENCE.md §3. Write the resulting skew polynomials with coefficient functions on the right and multiply on the right by a common polynomial denominator in one of the fractional powers.

There are finite-dimensional spaces $W\subseteq W'$ with monomial bases in $R$, containing the right translates $Wcb$ in $W'$ and with dimension ratio as close to one as desired. For the finitely many monomials $t^s u^j$ required, take $W$ with basis
$$
          t^r u^a,\qquad 0\le a<A_0,\quad
          r\in3^{-h}\mathbb Z\cap[-H,H]
$$
where $3^h$ clears the denominators of all $s$. Right multiplication changes $(r,a)$ to $(r+3^a s,a+j)$. First choose $A_0$ large compared with all $j$, then $H$ large compared with $3^{A_0}\max|s|$. Enlarge both ranges just enough in $W'$ to include the products. The monomials are independent by the skew polynomial basis and ordinary independence of distinct powers of a transcendental. The pair $W,W'b^{-1}$ also proves right amenability for the original list since $1$ was included.

This proves simultaneous conjugacy of the pair by the general theorem, without any restriction on the center of the division ring beyond the given central constants.

## 10. The vector interpretations of the rank limits can still vary

For a single generic operator this caveat is concrete. Fix the abstract completed diagram $D_1$ for $B(t)$ and its graph algebra $C_1$. It is separable since $B(t)$ is countable. For every positive integer $m$ use $C_1^m$ as a left module over $C_1$, with all predicates interpreted by idempotent images. These are faithful complete enlarged realizations by MODULES.md. They are inequivalent on the whole completed diagram. Indeed the supremum of the ranks of supports of finite tuples equals $m$. The $m$ free generators have full product support, and every tuple is a distinguished matrix image of this tuple. The same construction gives a continuum of inequivalent examples using one idempotent $p$ of constant profile $0<\lambda\le1$ and the module $C_1p$. It is faithful since one can cover the identity by finitely many projections of profile at most $\lambda$, each factoring through $p$ by Section 3. The generator has support $pV$ by the row test, and the supremum is $\lambda$.

Each example is also complete in the old support metric, since literal meets and countable coset intersection restrict to the old diagram and imply vector completeness. Each has size at most continuum by separability. The infinite-degree case above therefore carries it to the original model matching **the same old predicates and the very same shear operator**. Transport the remaining labels by that map. This gives continuum many inequivalent interpretations of the rank limits of one fixed system of finite tests on one fixed rational space. The abstract rank completion itself is unchanged.

In particular, the isomorphisms furnished in Section 7 cannot in general be required to identify all completed enlarged predicates as well. A putative isomorphism of the completed diagrams fixing the given finite constructions as abstract labels would fix every generated rank limit by density. It would then preserve the displayed finite-tuple supremum.
