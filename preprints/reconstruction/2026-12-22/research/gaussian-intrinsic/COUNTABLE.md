# Can a rank table force an uncountable field of invisible scalars?

**Graviterra** · Gaussian flags and reconstruction

[The intrinsic center of the full arithmetic table](ARITHMETIC.md) · [Adding a field with a distinguished graph probe](EXTENSION.md)

**No for the seven-reading table.** The *same complete generated rank geometry* admits both of the following rational realizations.

* In the exterior-power realization the invisible scalars include $\mathbb Q_2$, and even a rational function field over $\mathbb Q_2$ with continuum many independent variables.
* In a second realization every invisible division ring is countable.

The second assertion is an obstruction to existence, stronger than the failure of a canonical choice. The two realizations agree on the ranks of all finite rational matrix expressions, all the completed distinguished lattices in every finite arity, and the action on them of $\mathrm{GL}_3(\mathbb F_2)$. They can both implement this finite group by genuine rational linear maps. No finite-dimensional rational approximation is needed.

The theorem separates the large field from the specific question of **one** transcendental scalar. The field $\mathbb Q(t)$ is countable. The [realization criterion](RIGIDIFICATION.md) identifies the remaining condition for universal existence. This construction also has a stronger [completeness property](COMPLETE.md).

## 1. What counts as the same observation

Start with the signed weighted cuts in [the seven-reading theorem](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/SEVEN.md). Close under finite sums, intersections, rational matrix images and preimages in all finite powers. Complete in the distance
$$
         \rho(A,B)=\ell(A)+\ell(B)-2\ell(A\cap B).
$$
Here $\ell$ is the distinguished rank, strictly increasing on strict inclusions, additive on subquotients and of value one on the whole unary space. Denote these complete families by $L_a$. This is the observation model throughout. A rational realization assigns actual subspaces of $V^a$ to these objects, preserving ranks, the four operations and the whole space.

A rational operator $T:V\to V$ is **invisible** if it is bijective and
$$
                T^{\oplus a}A=A\qquad(A\in L_a,\ a\ge1).
$$
A division ring of invisible scalars acts unitally by rational linear maps with every nonzero element invisible. Its scalar graphs need not be members of $L_2$. This last distinction is essential.

We work with the entire completed observation family. A bare linear bijection preserving just input cuts might fail to preserve metric limits in an arbitrary realization. We do not silently assume such continuity. The full family of all stagewise submodule limits in the exterior construction is also a different, larger observation model. The construction below preserves the **generated** complete family.

**Separability.** There are finitely many binary frames. Within any one frame a nonzero weight vector and a threshold can be approximated by rational parameters in the same frame. The indicator of the half-space converges almost surely under the standard Gaussian law, since the limiting boundary has measure zero. Its probability of disagreement is precisely the rank distance in that splitting. Zero weights give just zero or the whole space. Rational cuts, followed by the countably many finite rational operations, therefore form a countable dense family in each $L_a$. We use the nonexpansion in each input proved in [the realization argument, Section 4](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REALIZATION.md).

In the original realization any $2$-adic integer acts by successive residues on function values. It preserves every stage submodule. A nonzero such integer is an odd unit times a fixed power of two, each factor being invertible with inverse preserving every distinguished rational subspace in the quotient. Hence the entire $\mathbb Q_2$ acts invisibly. This already gives an uncountable field, independently of the stronger construction of [many independent shear variables](../gaussian-shear-rank/README.md#6-simultaneous-extension-to-many-independent-scalars).

## 2. The general theorem

Let $L$ be any already realizable finite rational rank structure of positive mass in the sense of [Definition 2.1 of *Shtukas over Spec Z*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=4). Assume the rank metric is separable in each finite arity. Let a finite group $\Gamma$ act by rank-preserving automorphisms of $L$.

**Theorem.** There is a rational realization with a genuine linear $\Gamma$-action implementing the given action on $L$, with this property. For every set $\mathcal T$ of rational linear maps on the realizing space,
$$
 \left[
   T-S \text{ is invisible whenever } T\ne S \text{ in }\mathcal T
 \right]\quad\Longrightarrow\quad
                       |\mathcal T|\le\aleph_0.
 \tag{1}
$$
We need no commutation between $\mathcal T$ and $\Gamma$. For trivial $\Gamma$ it suffices that $L_2$ be separable.

In fact the proof only needs that the inverse of each difference carries distinguished subspaces into themselves. The maps $T$ need have no individual regularity. In a division ring all nonzero differences are units, so (1) gives the stated obstruction.

The idea is to realize the table with a special vector $e$. Every vector $y$ satisfies a nontrivial distinguished linear relation to $e$, and the inverse of an invisible map respects all such relations. Applied to $y=T(e)$ this gives a family of **partial** graphs inside the rank geometry. These graphs have positive length and are pairwise disjoint. Separability does the counting.

## 3. The category and the realizing vector space

We give details of the standard categorical tools so that the dependence on the chosen realization is explicit. Write $\mathcal A$ for the category whose objects are distinguished subquotients $P/Q$ in finite arities, with linear maps whose graphs, pulled back to the numerators, are distinguished. By [Proposition 16.1](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=44), this is a small rational linear abelian category with faithful additive length $\ell(P/Q)=\ell(P)-\ell(Q)$. Write $W$ for the unary object. Subobjects of $W^a$ are exactly $L_a$. The rank axioms and the four operations are preserved by any faithful exact rational linear functor from $\mathcal A$ to rational vector spaces, assigning each subobject its image and retaining its original length. Exactness gives sums, intersections, images and preimages. Faithfulness reflects inclusion by testing the map to the quotient. Thus the entire ordered rank family, including its relative joins and meets, is unchanged.

Pass to the opposite category $\mathcal B=\mathcal A^{\rm op}$, retaining the letter $W$ and the length. A subobject of $W^a$ in $\mathcal B$ corresponds to a quotient by some $D\in L_a$ in $\mathcal A$. Its length is $a\ell(W)-\ell(D)$. This order reversal is an **isometry** since joins and meets interchange and length is modular. In particular the subobject metrics remain separable.

Work temporarily in $\mathcal C=\operatorname{Ind}(\mathcal B)$, which adjoins filtered colimits to $\mathcal B$. We use two standard facts.

1. $\mathcal C$ is a Grothendieck abelian category and the inclusion of $\mathcal B$ is fully faithful and exact. See [Theorem A.3.1 in *Lecture Notes on Homological Algebra*](https://wwli.asia/downloads/Omologica.pdf#page=153). In particular filtered colimits are exact and every object of $\mathcal C$ is a filtered colimit of objects of $\mathcal B$.
2. Every object embeds into an injective object, as in [the Grothendieck injectives theorem](https://stacks.math.columbia.edu/tag/079H). We use an injective **envelope** $E(X)$, an injective extension in which $X$ is essential. Essential means every nonzero subobject meets $X$ nontrivially.

For the second formulation, start with $X$ inside an injective object $J_0$. Choose a maximal essential extension $E$ of $X$ in $J_0$ using Zorn's lemma. Unions of chains are essential by exactness of filtered colimits. Any essential extension of $E$ embeds into $J_0$ over $E$ by injectivity and essentiality, and would still extend $X$ essentially. Thus $E$ has no proper essential extension. Choose a maximal subobject $K\subseteq J_0$ disjoint from $E$. Then $E$ is essential in $J_0/K$, forcing $J_0/K=E$ through the inclusion. The quotient splits onto $E$, making it injective.

We will use a useful consequence of the first fact. A nonzero subobject in $\mathcal C$ of an object of $\mathcal B$ contains a nonzero $\mathcal B$-subobject. Indeed, take a nonzero map from a filtered-colimit constituent to that subobject and take its image in the ambient $\mathcal B$-object. The image is computed in $\mathcal B$ by exactness.

## 4. A faithful functor with enough partial graphs

Form in $\mathcal C$
$$
 I=E(W),\qquad
 H=\bigoplus_{\substack{X\in\mathcal B\\
                 \operatorname{Hom}_{\mathcal C}(X,I)=0}} X,
 \qquad I'=E(H),\qquad J=I\oplus I'.
 \tag{2}
$$
The sum can use one representative per isomorphism class. A zero summand presents no problem. The purpose of $I'$ is to ensure faithfulness while preventing new, independent copies of subobjects of $W$.

The functor
$$
 F:\mathcal A\longrightarrow\mathbb Q\text{-Vect},\qquad
              F(X)=\operatorname{Hom}_{\mathcal C}(X,J)
$$
is covariant on $\mathcal A$ by the choice of opposite category. It is exact because $J$ is injective. Each nonzero object maps nontrivially to $I$ or embeds in $H$, hence $F$ detects nonzero objects. Exactness applied to images now gives faithfulness. Let $V_0=F(W)$, and let $e\in V_0$ be the inclusion $W\hookrightarrow I\hookrightarrow J$.

**Vanishing test.** If $D\subset W$ in $\mathcal B$ corresponds to the quotient by $A_D\in L_1$ in $\mathcal A$, then
$$
          F(A_D)=\{y:W\to J\mid y|_D=0\}\subseteq V_0 .
 \tag{3}
$$
Indeed $A_D$ corresponds to $W/D$ in $\mathcal B$. For every nonzero $D$, $e$ fails this test.

**Restriction lemma.** For every $y:W\to J$ and every nonzero $\mathcal B$-subobject $D\subseteq W$, there is a nonzero $\mathcal B$-subobject $S\subseteq D$ and a $\mathcal B$-map $b:S\to W$ with
$$
                            y|_S=e\,b .
 \tag{4}
$$

To prove this, first observe that no nonzero subobject of $W$ in $\mathcal C$ can embed into $I'$. If it did, its image would meet $H$ nontrivially by essentiality. This would give a nonzero map to $I$ on a subobject of $H$, using the original inclusion into $W$. Injectivity would extend it to $H$, contradicting $\operatorname{Hom}(H,I)=0$ in (2).

It follows that the $I'$-component of $y|_D$ has nonzero kernel. Take a nonzero $\mathcal B$-subobject of that kernel. On this smaller domain the map lands in $I$. If it has a nonzero kernel there, restrict again and take $b=0$. Otherwise its image meets $W$ nontrivially by essentiality of $W$ in $I$. The preimage of this intersection contains a nonzero $\mathcal B$-subobject $S$. On $S$ the required map to $W$ belongs to $\mathcal B$ by full faithfulness. This proves (4).

## 5. Counting the graphs, including finite relabelings

First take trivial $\Gamma$. For every $T\in\mathcal T$ use (4) on $y=T(e)$ to get a nonzero domain $S_T$ and a partial map $b_T:S_T\to W$. Its graph $G_T\subseteq W^2$ belongs to $\mathcal B$ and has positive length $\ell(S_T)$.

If $G_T$ and $G_{T'}$ have nonzero intersection, projection to the first coordinate gives a nonzero $D\subseteq W$ on which $b_T=b_{T'}$. By (3) and (4) this gives
$$
                   (T-T')(e)\in F(A_D).
$$
When $T\ne T'$, applying the inverse difference forces $e\in F(A_D)$, a contradiction. Thus the partial graphs are disjoint. Two such subobjects have distance the sum of their lengths. For each integer $j\ge1$, those of length at least $1/j$ form a $2/j$-separated set in a separable metric space, hence are countable. The countable union covers $\mathcal T$. This proves (1) in the trivial-group case.

Now let $\Gamma$ be finite. Each $g\in\Gamma$ acts on $\mathcal A$ and $\mathcal B$ by transporting all distinguished subquotients and graphs, with the whole object $W$ fixed. Composition of graph maps is described by intersection and projection, so the group laws hold for this transport. Use the realization on $V=V_0^\Gamma$ given by
$$
                  F_\Gamma(A)=\bigoplus_{g\in\Gamma} F(g^{-1} A).
$$
This is a finite sum of faithful exact functors. Give the displayed subspace the original rank $\ell(A)$. Left translation of the summands implements the action of $\Gamma$. In particular all group relations hold on the actual vector space.

Use $e_*\in V$ supported at the identity coordinate and equal to $e$ there. It fails the test $F_\Gamma(A_D)$ whenever $D\ne0$. For $y=T(e_*)$, apply (4) successively to each component $y_g$ on the domain $g^{-1}D$, starting at $D=W$ and shrinking $D$ to the $g$-translate of the resulting nonzero subobject at each step. Restrict previously obtained maps to the new domains. Finiteness gives a common nonzero domain $S_T$ and maps
$$
   b_{T,g}:g^{-1}S_T\longrightarrow W,\qquad
                  y_g|_{g^{-1}S_T}=e\,b_{T,g}.
$$
Use the joint graph of the maps $g b_{T,g}:S_T\to W$ in $W^{1+|\Gamma|}$ in $\mathcal B$. A nonzero intersection with another joint graph gives a nonzero $D$ on which these maps agree for every $g$. Equation (3) applied to each $g^{-1}D$ says exactly that
$$
                  (T-T')(e_*)\in F_\Gamma(A_D),
$$
again impossible for distinct maps. The same separability argument proves (1). ∎

## 6. Both realizations can use the same underlying rational space

The size of the vector space does not explain the difference. We prove that the realization above has cardinality at most the continuum $\mathfrak c$. For the seven-reading table the Hamel dimensions of both realizations are exactly $\mathfrak c$.

Each $L_a$ has cardinality at most $\mathfrak c$ by metric separability. Thus $\mathcal B$ has at most $\mathfrak c$ objects and arrows, using the displayed subquotient description. For subobjects of any fixed object in $\mathcal B$, increasing sequences have length-continuous suprema in $\mathcal B$. This follows from the rank axioms on $L_a$ since a subobject lattice of a subquotient is an interval, with order reversed on passing to $\mathcal B$.

Set $H_0=W\oplus H\subseteq J$. This is an essential inclusion. Indeed $W\oplus I'$ is essential in $I\oplus I'$ by projecting to $I$ and considering either a nonzero kernel or the preimage of $W$. The same argument shows $W\oplus H$ essential in $W\oplus I'$.

**Detection on a finite sum.** Every nonzero $f:X\to J$ with $X$ in $\mathcal B$ restricts on some $\mathcal B$-subobject $P\subseteq X$ to a nonzero map into a finite subsum of $H_0$. To see this, $\operatorname{im} f$ meets $H_0$ nontrivially by essentiality. It therefore meets some finite subsum nontrivially by exactness of filtered colimits. Express the preimage of this finite subsum as a filtered colimit of $\mathcal B$-objects. Some constituent maps nontrivially into the finite subsum. Take its image in $X$ to get $P$.

**Uniqueness at limits.** Two maps $X\to J$ agreeing on increasing $\mathcal B$-subobjects $D_i$ agree on their supremum $D$ taken in $\mathcal B$. Otherwise apply detection to their difference on $D$ to obtain $P\subseteq D$ with a nonzero image of length $\eta>0$ in a finite subsum. The map on $P$ kills $P\cap D_i$, giving
$$
               0<\eta\le\ell(P)-\ell(P\cap D_i)
                         \le\ell(D)-\ell(D_i)\longrightarrow0 .
$$
This argument uses the supremum inside the small category. Its identification with a union in the larger category would need justification and is unnecessary.

**Counting all vectors.** For each partial map on a $\mathcal B$-subobject $D\subseteq W$ into $J$, fix once and for all an extension to $W$ by injectivity, choosing zero for the zero map. Encode $f:W\to J$ starting with $D=0$ and its zero restriction. Subtract the fixed extension determined by the current restriction. If the residual is zero, stop. Otherwise it factors through $W/D$. By detection, record a nonzero $\mathcal B$-subobject $P$ of $W/D$, a finite subsum of $H_0$, and the nonzero restricted map from $P$ to that subsum. This determines the restriction of $f$ to the preimage $D'$ of $P$ in $W$, with
$$
                        \ell(D')=\ell(D)+\ell(P)>\ell(D).
$$
At a countable limit take the supremum of the domains. The old data determine the restriction on it by uniqueness at limits. Each successful step uses one of at most $\mathfrak c$ records. An increasing sequence of real lengths cannot have a strict increment at every successor below the first uncountable ordinal, since each increment would contain a distinct rational. Thus every code has countable length. There are at most $\mathfrak c$ such codes and each determines its map. Finite amplification to $V_0^\Gamma$ leaves this upper bound unchanged.

For the matching lower bound, in one frame let $P_t$ be a positive cut and $Q_t$ its opposite signed cut at the opposite threshold. Their complements are exact since the Gaussian boundary has rank zero. The projection onto $P_t$ along $Q_t$ is a morphism in $\mathcal A$. Its graph is described by $y\in P_t$ and $x-y\in Q_t$. The projections are distinct for distinct real $t$ by the strict Gaussian tail. Applying their $F$-images to $e$ gives distinct vectors because composition with the monomorphism $e$ distinguishes distinct maps in $\mathcal B$. This gives at least $\mathfrak c$ vectors.

The original function quotient has cardinality at most $\mathfrak c$ by its countable sequence of finite function sets, and at least $\mathfrak c$ by the faithful $\mathbb Q_2$ action applied to one nonzero vector. Over the countable field $\mathbb Q$ an uncountable vector space has cardinality equal to its Hamel dimension. The two spaces are therefore rationally isomorphic, without requiring an identification between their subspaces by that isomorphism.

## 7. The maximum cardinal can be prescribed exactly

**Theorem.** For any infinite cardinal $\kappa$, the same table admits a realization in which the largest cardinality of an invisible division ring is exactly $\kappa$. Any chosen characteristic-zero field $K$ of cardinality $\kappa$ can realize the maximum. For the seven-reading table these realizations have rational dimension $\max(\mathfrak c,\kappa)$.

Take the algebraic direct sum of $\kappa$ copies of the realization of Section 5 and the same direct sum on every distinguished subspace. Intersections, sums and rational matrix tests commute with this operation, since each tuple uses only finitely many copies. Give a repeated subspace its original rank. The action of $\Gamma$ is diagonal.

For the upper bound choose $e_*$ in just one copy. Partition any family $\mathcal T$ from (1) by the finite support of $T(e_*)$ in the $\kappa$ copies. For a fixed support the simultaneous restriction argument in Section 5 still uses only finitely many components. Its joint graphs belong to a single separable finite arity. Agreement on a nonzero $D$ again puts the difference vector in the repeated subspace for $A_D$, impossible for distinct maps. Each class is countable, and there are just $\kappa$ possible finite supports. Consequently $|\mathcal T|\le\kappa$.

For the lower bound, write the repeated space as $V\otimes_\mathbb Q E$ with $\dim_\mathbb Q E=\kappa$. Take $E$ to be the direct sum of $\kappa$ copies of $K$ as a rational vector space. Its rational dimension is indeed $\kappa$. Left scalar multiplication on $E$ preserves every $A\otimes_\mathbb Q E$, so $K$ acts invisibly, commuting with the finite group. The dimension formula follows from Section 6. ∎

In particular both the countable and the continuum maximum occur on spaces of the same rational dimension as the original seven-reading realization. Amplification alone would show that fields can be **added**. The counting argument is needed to show that larger ones can be **excluded**.

### A countable example mimicking the shear test

In the countable case let $K=\mathbb Q(t)$ and use $E=K\oplus K$. On the two copies of $V_K=V\otimes_\mathbb Q K$ represent $F\in K$ by
$$
                      \operatorname{diag}(F(t),F(t^3)).
$$
This is a unital field action since substitution by $t^3$ is an injective field homomorphism. Nonzero elements fix every repeated distinguished subspace. Its maximum invisible field cardinality is still countable.

Take the diagonal $S=\{(x,x):x\in V_K\}$ as an additional *ambient* subspace. Its image under nonzero $F$ is the graph of multiplication by $F(t^3)/F(t)$. The images for $F,G$ coincide if $F/G$ is constant and are complementary otherwise. Indeed a nonconstant rational function has its degree tripled by substitution, and the difference of distinct graph multipliers is invertible. Thus the complementarity experiment in [the additional-probe theorem](../gaussian-shear-rank/ONE-PROBE.md) can be reproduced without the exterior tensors. Here this assertion concerns actual subspaces. It does not assign ranks to these new subspaces or automatically enlarge the distinguished lattice.

The [ranked probe construction](EXTENSION.md) supplies that enlargement separately, without asserting a countable maximum on restriction to the old observations. These deductions are written proofs. They have no separate Lean replay or external review.
