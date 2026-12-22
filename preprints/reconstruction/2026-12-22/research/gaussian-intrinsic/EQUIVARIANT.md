# Simultaneous conjugacy respecting prescribed frame permutations

**Graviterra · Gaussian flags and reconstruction · Written proof**

Use the hypotheses of NONAMBIENT.md, including its simultaneous results for a commutative field and the pair consisting of the shear and the cubing operator. Let $\Gamma$ be the binary relabeling group or any subgroup, $d=|\Gamma|$, and let the two realizations have prescribed genuine rational implementations $L_g$ of its action on the old complete predicates. Suppose the group also acts on the two systems of finite terms $D_0$ compatibly with their identification. For example all named new operators can commute with the frame maps, or the group can act on the named field by the same specified automorphisms fixing $B$.

**Theorem.** The simultaneous isomorphism matching the old predicates and the new operators can be chosen to intertwine the prescribed frame maps as well. It extends any partial equivariant match between invariant rational subspaces of cardinality less than continuum preserving and reflecting all $D_0$ predicates. We do not require that the group maps on vectors respect the interpretations of the rank limits in $D_1$.

The last distinction matters. The crossed product from RAW-SIZES.md §7 treats actual actions on all the predicates of a complete diagram. Here only the old predicates and the finite terms with the additional operators are assumed to be respected. We use the old outerness obstruction and construct independent **whole orbits** for the finite tests.

## 1. Invariance under differently relabeled old maps

Write $\alpha_g$ for the action on the old operator algebra $A$. It fixes all old central events, as in RAW-SIZES.md §7. By INTERTWINERS.md there is no nonzero old map $b$ with
$$
                 b\,\alpha_g(a)=\alpha_h(a)b
              \quad(a\in A),\qquad g\ne h.                         \tag{1}
$$
Indeed apply the equality to old projections onto all individual cuts, after changing the parameter by $\alpha_g^{-1}$.

We claim that every $Y\in(D_1)_d$ invariant under the diagonal maps
$$
                        D(a)=\bigoplus_{g\in\Gamma}\alpha_g(a)
                             \qquad(a\in A)
$$
is a product of central events, independently in its $d$ slots.

First in the old diagram allow any fixed number $s$ of repetitions in each slot, with the same diagonal action in these repetitions. Every invariant old label then splits as a product over $g$, with a measurable $B$-coefficient subspace on each block. For one block this is ALGEBRAIC.md §2 since $\alpha_g(A)=A$. Induct on the number of blocks. Split off the first block and consider the two projections of the label and its two axis intersections. They are invariant, so each is a product of coefficient subspaces by induction. Inside the projected labels choose invariant complements of the axis intersections by taking coefficient-space complements on each of the countably many pieces. Intersecting the original relation with the product of these complements gives the graph of an isomorphism between them. Indeed any element may be stripped of its two axis components independently. The graph is invariant. Extend its map by zero along invariant coefficient complements in the ambient first block. Every entry into a remaining block would be a map as in (1), so vanishes. This proves the product assertion.

For enlarged $Y$ use exactly the finite coefficient transfer and minimization of NONAMBIENT.md §§1–2. We give the rank details. Approximate $Y$ to error $\epsilon$ by a term $P$ of input arity $a$, and take coefficient spaces of dimensions $s,s'$ with $a(s'-s)\le\epsilon s$. The old transferred label $\widehat P$ satisfies
$$
 \sup_b \left[r\!\left(\widehat P+D(b)^{(s)}\widehat P\right)
                                          -r(\widehat P)\right]\le6\epsilon s .
$$
Indeed the matrices $D(b)$ are old, so transfer on the two-witness presentation for the sum gives precisely that sum. Reordering the slots groups the $s$ copies per frame. The same largest-minimizer argument gives an old invariant label within $12\epsilon s$ of $\widehat P$, because the maps $D(b)^{(s)}$ are closed under rational pencils and the old algebra is spanned by units. This invariant label splits across the $d$ blocks. For each block projection, the projected $\widehat P$ is the transferred label of the projected $P$, using its projected readout. Hence its rank divided by $s$ differs from the corresponding projected rank of $Y$ by at most $2\epsilon$. The same holds before projecting. Letting $\epsilon$ decrease to zero in the additive rank identity for the nearby split labels gives
$$
                            r(Y)=\sum_g r(\pi_gY).
$$
By inclusion and strictness $Y=\prod_g\pi_g Y$. Each projection is invariant under all of $A$, so is a central event by NONAMBIENT.md §2. This proves the claim.

## 2. A rank lemma for one row used in every frame

For an old row $b\in A^{1\times m}$ define
$$
         D(b):\ (V^m)^\Gamma\to V^\Gamma,\qquad
                  (y_g)_g\longmapsto(\alpha_g(b)y_g)_g .
$$
For any enlarged label $H\subseteq(V^m)^\Gamma$ and measurable function $k$ with $0\le k\le\min_g h_{\pi_g H}$, and any enlarged label $X\subseteq V^\Gamma$, one has
$$
       \sup_b [r(X+D(b)H)-r(X)]
                  \ge \int\min(k,d-h_X)\,d\mu .                   \tag{2}
$$
Here $h$ denotes the old central rank profile. In the case $m=d$, if every projection of $H$ onto a block is the full $V^d$, then **some single row** has $D(b)H=V^\Gamma$.

Write $f_H(X)$ for the supremum. First we show the weaker bound
$$
                    f_H(X)\ge d^{-1}\int \min(k,1)(d-h_X)\,d\mu .          \tag{3}
$$
Minimize $f_H(Y)+d^{-1}\int \min(k,1) h_Y$ on the enlarged target lattice. The continuous submodularity proof in NONAMBIENT.md §3 applies since rational pencils stay in this row space and its left action by any $D(u)$ for an old unit $u$ permutes the candidates. Hence the largest minimizer is invariant under every $D(a)$. By Section 1 it is a product of central events.

On a central piece where the minimizer omits at least one coordinate $g$, a row can realize in that coordinate gain up to the integral of $\min(k,1)$ by the old transversality theorem NONAMBIENT.md §3, applied to $\pi_gH$ and the first unary slot. Arbitrary old rows are available in that component by $\alpha_g^{-1}$. Choose one omitted coordinate on each such piece. The corresponding choices of row paste together since old central projections are fixed. On the full part the weighted summand already equals the integral of $\min(k,1)$ there, and on every other part the row gain supplies at least this much. This proves (3).

For (2), at a candidate $b$ write $Y=X+D(b)H$, $u=h_Y-h_X$ and $H'=H\cap D(b)^{-1}X$. Each block projection of $H'$ has profile at least $k-u$, since the rank removed from $H$ is $u$ locally. Let $\delta=(\min(k,d-h_X)-u)_+$. The remaining target deficit $d-h_Y$ is at least $\delta$. The pencil rank increase on the kernel $H'$ gives a supremal improvement at least $f_{H'}(Y)$, which by (3) is at least
$$
              d^{-1}\int\min(\delta,1)\delta\,d\mu
                                    \ \ge\ d^{-2}\left(\int\delta\,d\mu\right)^2.
$$
The last inequality uses $\delta\le d$. Along a maximizing sequence the positive deficit tends to zero in integral, proving (2).

For attainment when $m=d$ and all input projections are full, let the current image be $Y=D(b)H$ with remaining deficit profile $\delta=d-h_Y$, and put $e=\int\delta$. If $e>0$, the kernel $H'$ has all its block projections of profile at least $\delta$. Choose an old unary projection $p$ of profile $\delta/d$. There is a row $c$ such that for $Z=D(pc)H'$,
$$
                    \int \min_g h_{\pi_gZ}\,d\mu>e/(2d).
$$
Indeed for each individual $g$ the largest projected profile is $\delta/d$ by old transversality onto $\alpha_g(p)V$. By simultaneous approximation along rational pencils choose one row within $e/(2d^2)$ in rank for every projection. The integral of the maximum of the nonnegative profile deficits is bounded by the sum of their integrals.

Now (2) in the case $m=1$, with input $Z$ and target quotient over $Y$, gives a single old $a\in A$ with gain greater than $e/(2d)$ since the minimum input profile is bounded by $\delta$. Thus some rational multiple of the row $apc$ added to $b$ improves the rank by more than $e/(2d)$ by the same kernel inequality. The change in the old row rank is at most $e/d$. Repeating gives summable changes and a geometric decrease of the deficit. The limit row in the complete old algebra attains full target rank. This proves the assertion.



## 3. Independent whole orbits over parameters

For a tuple $v$ and a parameter set $S\subseteq V$, define the vertical direction
$$
             J(v/S)=\bigcap_{\substack{x\in S^{<\omega},\ P\in D_0\\
                           (x,v)\in P}} \{u:(0,u)\in P\}.
$$
Use also the empty parameter list. This is a $D_1$ label and its membership is a literal intersection by NONAMBIENT.md §4. Enlarge $S$ to its rational span without changing the definition, by rational preimages.

Two elementary facts about these directions will be useful. For a coordinate projection or any matrix $C$ whose graph belongs to $D_0$,
$$
                           J(Cv/S)= C J(v/S).                      \tag{4}
$$
One inclusion follows by pulling back each positive test. For the other intersect finitely many positive conditions, using all their parameters in one list, and push the tuple variables through $C$ while retaining the parameters. This is a positive test on $Cv$ with vertical direction the image of the finite intersection of the original verticals. Now use a decreasing sequence of finite intersections tending in rank to $J(v/S)$ and continuity of image. Second, if $J(v/S)$ is the whole ambient product and $J(w/(S\cup\{v_i\}_i))$ is full too, then $J((v,w)/S)$ is full. Indeed any positive test has full vertical over $w$ and its projection to the $v$ slots has full vertical there.

Say that $v$ is free over $S$ when $J(v/S)$ is full. Fix $S$ invariant under the frame maps of cardinality less than continuum. There is a tuple $v\in V^d$ free over $S$. Use NONAMBIENT.md §6 or §7 for the whole unary space and group its independent vectors into continuum many disjoint lists of $d$ vectors. For each fixed parameter tuple $x$ of length $p$ only countably many such lists can fail the freeness test with $x$. Indeed for finitely many distinct offenders and witnesses $P_j$, the finite relation saying that some common $a\in V^p$ satisfies $(a,t_j)\in P_j$ for all $j$ holds on the offending lists, hence on the full product by independence. Projection before eliminating $a$ bounds the sum of the positive vertical deficits by $p$. This proves countability and leaves a choice over all parameters.

Let $H=J((L_gv)_{g\in\Gamma}/S)$. Every projection onto a block $g$ is full by (4) and invariance of the finite family and parameters under the group. Apply Section 2 to obtain an old row $b$ with $D(b)H=V^\Gamma$. By (4) again, for $y=bv$ the **entire orbit tuple** $(L_g y)_g$ is free over $S$. Repeating finitely many times, adjoining each orbit to the parameters as we go, gives any prescribed finite number of orbits jointly free over $S$.

## 4. Lifting an equivariant partial map

Take an equivariant partial isomorphism as in the theorem and a new source vector $v$. Instead of just its image, seek the image of the tuple $(L_gv)_g$ all at once. For a tuple $t\in V^\Gamma$ let
$$
                         (\rho_h t)_g=L_h\,t_{h^{-1}g}.
$$
The source tuple is fixed under this genuine action, and any fixed tuple is the orbit of its identity component. In the target prescribe all positive $D_0$ memberships of the source tuple over the domain of the partial isomorphism. As in NONAMBIENT.md §7, projection gives finite satisfiability and enlarged coset intersection gives a simultaneous solution. The solutions form a coset of a $D_1$ direction $J$ which is a literal intersection of $D_0$ verticals. The coset is invariant under $\rho_h$ by equivariance on old parameters and compatibility of the action on $D_0$. Average one solution over $\Gamma$ to obtain a fixed solution $t_0$. In particular $J$ is stable under all $\rho_h$ as a subspace of vectors.

Choose an **old** complement $O$ to $J$ by NONAMBIENT.md §3, and let $p$ project onto $J$ along $O$. Then $p_h=\rho_h p\rho_h^{-1}$ is exactly the projection onto $J$ along the old complement $\rho_h O$. This conclusion uses no transfer of general enlarged labels under the frame maps. Each $p_h$ has graph given by a family of finite conditions, namely output in $J$ and input minus output in $\rho_h O$.

Enlarge the target parameter set by $t_0$ and its frame translates. By Section 3 choose $w\in V^\Gamma$ so the list $(\rho_h w)_h$ is jointly free over these parameters. It is just a permutation of the slots of $d$ jointly free whole orbits. Use the perturbation
$$
                   t=\sum_{h\in\Gamma}\rho_h p w
                         =\sum_h p_h\rho_h w\in J.                 \tag{5}
$$
It is fixed by $\rho$. We claim that any positive finite condition on $t$ over these parameters has vertical direction containing $J$. In fact pull the condition back to the free list via the sum of the $p_h$. The resulting relation on parameters and list is an intersection of $D_0$ labels. To verify this, use witnesses for the outputs of the projections and impose their graph conditions together with the given finite condition on their sum. Any intersection of finite labels is a decreasing rank limit of finite intersections. Projecting this limit gives the same label as taking the meet of the projected finite intersections, by rank continuity and monotonicity. All these identities hold on vectors by literal meets. Freeness therefore forces the vertical of the pullback to be full. The range of the sum of the $p_h$ on independent inputs is $J$, proving the claim.

Consequently $t_0+t$ violates none of the required negative conditions whose vertical fails to contain $J$. For a remaining negative condition its vertical contains $J$, so no positive solution can violate it, by transferring finite solvability back to the source and using coset intersection there. Thus $t_0+t$ correctly matches the whole orbit tuple, and the partial isomorphism extends equivariantly to its rational span with the original domain. Back-and-forth through enumerations of length at most continuum completes the proof.

The proof applies to the stated finite group and to any of its subgroups, because the pairwise obstruction (1) remains valid. It applies in particular to a scalar action commuting with all prescribed relabelings, or to the joint action of the shear and its cubing operator when both commute with those relabelings. No assertion about merely discontinuous raw permutations of the original cuts is intended.
