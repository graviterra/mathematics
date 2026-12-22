# Every distinguished summand divides into any number of isomorphic pieces

**Graviterra** · Gaussian flags and reconstruction

Let $D$ be the complete generated seven-reading Gaussian diagram and let $V$ be its mass-one unary space. Put
$$
 A=\{b\in\operatorname{End}_{\mathbb Q}V:\operatorname{graph}b\in D_2\}.
$$
The algebra $A$ is specified by the diagram itself. In particular, a ring identity about these graphs holds in every faithful realization. Elements of $A$ **need not** preserve the input cuts. Requiring that too restricts to the commutative ring $C(D)$ in the [scalar criterion](RIGIDIFICATION.md).

**Theorem.** For every idempotent $p\in A$ and integer $d\ge1$, $pV$ is a direct sum of $d$ isomorphic distinguished summands, with distinguished projections and distinguished isomorphisms. In particular $A$ contains a unital copy of $M_d(\mathbb Q)$ for each $d$.

Two consequences are worth separating.

* If $f$ has degree $d$ over an observed subfield of the independent shear field, a generated total map agrees with $f$ on a space of rank exactly $1/d$. Thus the degree bound of [the subfield theorem](SUBFIELDS.md) is sharp for **every** finite degree.
* The algebra of generated graphs itself contains a copy of $\mathbb Q(t)$ that is **visible**, even without naming any shear graphs. This does not settle the existence of such a field in $C(D)$.

The proof is by contradiction. Failure of divisibility would give a finite-dimensional matrix representation over a division ring in which chosen low-rank projections vanish. The signed frame rules then force an impossible binary symmetry. The ring argument below does not assume that $A$ is von Neumann regular or that all distinguished subspaces have distinguished complements.

## 1. A complete algebra of operators

Write $\ell(a)=r(\operatorname{im}a)$ for $a\in A$. The graph operations give composition, sums and inverse maps for distinguished bijections. Rank-nullity gives
$$
 \ell(a+b)\le\ell(a)+\ell(b),\qquad
 \ell(ab)\le\min(\ell(a),\ell(b)),\qquad
 \rho(G_a,G_b)=2\ell(a-b).
$$
The algebra is complete in the resulting metric. Indeed a limit of graphs has full first projection and zero vertical kernel by continuity of projection and intersection, so is again a graph. The same holds in an idempotent corner $pAp$ with identity $p$. There, an endomorphism of $pV$ is invertible exactly when it has rank $r(pV)$. In particular a left inverse suffices. We write $q\le p$ for idempotents with $pq=qp=q$.

Two idempotents are equivalent if their images are isomorphic by distinguished maps. Such maps between summands extend by zero and belong to $A$. Orthogonality means both products are zero. The ranks of finitely many orthogonal idempotents add. Every distinguished subspace used as a summand below is the image of a specified idempotent.

**Fitting decomposition.** If $a\in pAp$, on $pV$ take
$$
               L=\bigwedge_n\operatorname{im} a^n,\qquad
               N=\bigvee_n\ker a^n .
$$
These distinguished limits have ranks adding to $r(pV)$. Continuity of image under $a$ gives $aL=L$. Hence $a$ is invertible on $L$ by rank-nullity. It follows that $L\cap\ker a^n=0$ for every $n$, and therefore $L\cap N=0$. The two subspaces sum to $pV$ and are invariant under $a$. Their projections have distinguished graphs since a direct sum is a finite linear description. On $N$, the ranks of the powers tend to zero by the kernel formula. If $\ell(z^n)\to0$ in a corner, the geometric series for $1-z$ converges there, since its tails factor through $z^n$. In this paragraph the identity is that of the relevant corner.

## 2. From a corner with no equivalent pair to a Boolean algebra

Suppose $e$ is a nonzero idempotent containing no two nonzero orthogonal equivalent idempotents. We will contradict this assumption. Write $R=eAe$, and use $1$ for $e$ inside $R$. Define
$$
 J=\{z\in R:1-bz\text{ is invertible for all } b\in R\}.
$$
This is a two-sided ideal. Closure under addition follows by factoring $1-b(z+w)$ through $1-bz$. Closure under right multiplication uses the fact that $1-uv$ is invertible if and only if $1-vu$ is, with inverse $1+v(1-uv)^{-1}u$ for the latter. Left multiplication and negatives are immediate. On any smaller idempotent corner, a unit there plus an error in $J$ in that corner is still a unit, by extending by the identity on the complement.

For $p\le e$ and $q=e-p$, every $p a q$ belongs to $J$. Indeed the invertible part of $q b p a q$ on $qV$ must vanish. Otherwise its nonzero invertible summand injects by $p a q$ into $pV$ with a distinguished left inverse obtained from $q b p$ and the inverse on that summand. This displays equivalent orthogonal subidempotents. Thus $q b p a q$ has powers of rank tending to zero. In the decomposition $pV\oplus qV$, $1-bp a q$ is triangular with invertible diagonal entries. This proves the claim, including the reverse direction with $p,q$ exchanged. Hence all idempotents are central modulo $J$.

Every $z\in R$ with $\ell(z^n)\to0$ belongs to $J$. If for some $b$ the operator $bz$ had a nonzero invertible summand with projection $p$, then $p b z p$ would be invertible in $pRp$. Since the off-diagonal error lies in $J$, the product $(p b p)(p z p)$ would also be invertible there. Thus $p z p$ is invertible. For every $n$, $p z^n p$ agrees modulo $J$ with $(p z p)^n$ and so is invertible. This contradicts $\ell(z^n)\to0$. Therefore $bz$ has vanishing power ranks for every $b$, and the geometric series proves the assertion.

By the Fitting decomposition, every element of $\overline R=R/J$ is a unit times a central idempotent. Use the invertible part for the unit, extending it by the identity on the other part. The remaining part belongs to $J$. The idempotent is the unique support of the element, determined by the principal ideal it generates. If the element itself is idempotent, it equals this support. Thus all idempotents of $\overline R$ are central and lift to idempotents of $R$. They form a Boolean algebra $\mathcal B$ with multiplication for meet and $1-p$ for complement.

The weight $w(\bar p)=\ell(p)$ of an idempotent class is well defined. Two congruent lifts $p,p'$ are conjugate by $p'p+(1-p')(1-p)$, which is congruent to the identity and intertwines them. A finite disjoint family of classes admits orthogonal lifts. After lifting some, compress a lift of the next by their complementary idempotent on both sides and take its invertible-part projection there. This still represents the given class by the support description. Thus $w$ is finitely additive with total mass $\ell(e)>0$.

## 3. Finite matrix tests that ignore prescribed small projections

For an ultrafilter $\mathcal U$ on $\mathcal B$, let $J_{\mathcal U}$ consist of those $z\in R$ for which $\bar z u=0$ for some $u\in\mathcal U$. This is an ideal by centrality and closure of the filter under meets. The ring $\Delta=R/J_{\mathcal U}$ is a division ring. An element surviving the quotient has its support in the ultrafilter and therefore becomes a unit. Rational scalars survive, so the characteristic is zero.

Use the right $\Delta$-vector space
$$
    W_\mathcal U=Ae\,/\,\{x\in Ae:y x\in J_{\mathcal U}
                                      \text{ for every }y\in eA\}.
$$
The denominator is a left $A$-module and right $R$-module, containing $AeJ_{\mathcal U}$. Thus $A$ acts by right-linear operators. The class of $e$ is nonzero. Write $[x]$ for vector classes.

**Lemma.** Given a countable list of idempotents $f_i\in A$ with $\sum_i\ell(f_i)<\ell(e)$, some $W_\mathcal U$ is nonzero and finite dimensional over its division ring, with every $f_i$ acting by zero.

**Proof.** For an idempotent $f\in A$ and $m\ge1$, the event $\dim_\Delta f W_\mathcal U\ge m$ is a union of basic ultrafilter events $\{u\in\mathcal U\}$, $u\in\mathcal B$, every finite subunion having Boolean weight at most $\ell(f)/m$. To show this, take $m$ independent vectors with representatives $x_j\in fAe$. There are $y_i\in eAf$ such that
$$
              y_i x_j=\delta_{ij}e\pmod{J_\mathcal U}.
$$
Indeed these row functionals separate vectors in $fW_\mathcal U$ by its definition. The row values on the $x_j$ form a left $\Delta$-subspace of $\Delta^m$. If proper, a nonzero right column killed by all these rows would contradict independence, by finite elimination over a division ring. Choose one common $u\in\mathcal U$ witnessing all these congruences modulo $J$ after multiplication by $u$ in $\overline R$. The same equations then hold in the division ring of every ultrafilter containing $u$, proving the basic-event claim.

For a finite union refine the events to disjoint Boolean pieces and lift them to orthogonal $p_l\in R$. For each piece use one of its witnessing lists $x_{lj},y_{li}$. Set $p=\sum_l p_l$ and
$$
             X_j=\sum_l x_{lj}p_l,\qquad
             Y_i=\sum_l p_l y_{li}.
$$
Then $Y_iX_j=\delta_{ij}p$ modulo $J$, because distinct Boolean pieces are central and disjoint modulo $J$. The matrix $(Y_iX_j)$ is invertible on $(pV)^m$. To see this, its entries are the identity matrix plus errors in $pJp$, so the first diagonal pivot is invertible and elimination leaves the same form for the smaller matrix. Induct. The matrix factors through $fV$ by the column and row lists. Rank-nullity now gives $m\ell(p)\le\ell(f)$, as asserted.

Choose $m$ so large that $1/m+\sum_i\ell(f_i)<\ell(e)$. The union of the bad basic events for $\dim W_\mathcal U\ge m$ and for $\dim f_i W_\mathcal U\ge1$ cannot contain a finite cover of the Boolean unit, by the finite-union bounds. Their complements have the finite intersection property and extend to an ultrafilter. This proves the lemma. ∎

## 4. What the seven frames forbid

We show that the lemma is impossible for this diagram. Use the common score splittings from the [seven-reading construction](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/SEVEN.md). Every fixed frame has commuting score-bin projections in $A$, using the upper and lower cuts of each score and of the sums considered here. Those projections have distinguished graphs because complementary cuts specify projection onto one along the other. Every finite family of simultaneous bin projections obeys the usual identities for intersection and disjoint union within that frame. These identities can be verified in the common lifted monomial basis. The rank of a bin equals its probability.

These properties transfer where needed to **any** ring representation of $A$ on a right vector space. The image of an individual upper-cut projection is independent of its chosen lower complement, since two projections $P,Q$ with common image satisfy $PQ=Q,\ QP=P$. The same applies to lower-cut projections and to the total and plane flags. Any inclusion of images also persists, by $PQ=Q$ when $\operatorname{im} Q\subseteq\operatorname{im} P$. Only algebraic identities of these projections are required.

Take all ordered binary frames and, within each, the coordinate scores and sums of two coordinate scores. Choose the following countable list of exceptional projections.

1. For each listed score, the two tails outside a sufficiently large bounded interval.
2. For each listed score and rational threshold, a sufficiently narrow open interval containing the threshold.
3. For each pair of different coordinates in a common frame, a sufficiently thin band around equality.

All endpoints can be rational. The band in item 3 uses the two signs of the score difference. All listed scores and differences are nonconstant Gaussian. Hence we can make the sum of all ranks strictly smaller than $\ell(e)$, allowing a summable positive budget for the countable list. Include all relabelings of each chosen projection, allowing for the finite group in that budget.

Apply the lemma to this list and take the direct sum of the finite representation over all group twists. In detail, a binary relabeling $h$ acts on the graph algebra by the induced transformation of graph labels. This is an algebra automorphism since the operations defining sums and compositions are preserved. On copy $h$ use the representation precomposed by $h^{-1}$. Left permutation then realizes the group on vectors. The resulting nonzero space is still finite dimensional over the same division ring, and all exceptional projections vanish.

In each frame the transferred projections for rational thresholds now give **actual finite real score lists** in a common decomposition. Indeed the increasing or decreasing chains of projections change only finitely many times, since a strict change of nested commuting projections changes image dimension. The tails vanish, and the removed neighborhoods prevent any surviving level from being a rational threshold. The finitely many commuting projections split simultaneously by successive image and kernel decompositions. On a nonzero joint piece, nested rational bins specify one real value per coordinate and per sum. A sum value must equal the sum of the two coordinate values. Otherwise three sufficiently fine rational bins around these values have empty simultaneous score region, so their projection product was already zero in $A$. The same reasoning with the deleted bands shows that two different coordinate values on a joint piece cannot agree. In particular, two points occurring together in a frame have different upper flags on this finite space.

We next give the contradiction directly, using the diagonal extraction argument of [the earlier transport proof](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/previous/SEPARATION.md).

Let $p,q,r$ be the standard binary basis. Write $X$ for the group element sending $p$ to $p+q$, $Y$ for the one sending $q$ to $q+r$, with the other basis elements fixed in each case. Use the same letters for their implementing operators. Then $Z=XYXY$ sends $p$ to $p+r$, fixes $q,r$, commutes with $X,Y$, and satisfies $Z^2=1$.

Write $a,b,c$ for the three scores in this frame. The lower flag of $a$ is the negative singleton for the plane $\langle q,r\rangle$. The lower flag of $-c$ is the positive flag of $r$. Both are preserved by $Z$. In addition $Z$ preserves both signs of $L=a+c$, since it preserves the plane $\langle p,r\rangle$ and its complementary direction $q$. Therefore $Z$ commutes with the bin projections of $L$ and is triangular in each of the $a$ and $-c$ gradings.

Let $D_a$ and $D_{-c}$ be diagonal extraction in those two finite gradings, so $D_a(Z)=\sum_i P_i ZP_i$ for the distinct $a$-level projections. Set $B=D_a(Z)$ and $C=D_{-c}(Z)$. The commuting frame projections make the two extractions commute. Both $B,C$ commute with the $L$ projections. The operator $B$ also commutes with the $a$ projections, hence with the $-c$ projections by $-c=a-L$ on the finite joint pieces. Similarly $C$ commutes with the $a$ projections. It follows that
$$
                 B=D_{-c}D_a(Z)=D_aD_{-c}(Z)=C.
$$
Now $Y$ fixes $p$ and its dual, so it commutes with all the $a$ projections. Since it commutes with $Z$ it also commutes with $B$. Likewise $X$ commutes with $C$, as it fixes $r$ and its dual. Thus $B=C$ commutes with $Z=XYXY$.

Triangularity gives $B^2=D_a(Z^2)=1$. Hence $ZB$ is an involution whose diagonal in the $a$ grading is the identity. Its difference from the identity is strictly triangular and nilpotent. In characteristic zero such an involution is the identity, since $ZB+1$ is invertible by a finite geometric series. Thus $Z=B$. This preserves the upper flag of $p$, even though $Z$ sends it to the upper flag of $p+r$. Those flags differ by the frame containing both points and the deleted equality band. This contradiction proves that **every nonzero idempotent in $A$ contains two orthogonal equivalent nonzero idempotents**.

## 5. Packing the summands

Fix a nonzero $p\in A$ with $p^2=p$ and a desired size $d\ge2$. Every nonzero subidempotent contains $d$ equivalent orthogonal nonzero subidempotents. Indeed split off a pair as just proved, find a pair inside the first of them, and transport that pair by an isomorphism to the second. Iterate until at least $d$ pieces are present, retaining any $d$.

Take a maximal collection of such $d$-tuples in $pAp$, orthogonal across tuples as well as within each tuple. Zorn's lemma applies by taking unions of chains. The collection is countable since finite orthogonal sums have rank at most $\ell(p)$. Sum all its projections in the rank metric. The sum exists since the tail ranks tend to zero, and is an idempotent by continuity of multiplication. If it were different from $p$, the remaining idempotent could host another tuple. Thus the sum is $p$.

For each position $1\le j\le d$, sum the projections in that position over the tuples. The resulting projections are orthogonal, sum to $p$ and are equivalent. Indeed, within each tuple choose isomorphisms between positions, extending by zero off their source projections. The sums of the respective maps converge since each term's rank is bounded by its source rank. The inverse maps converge for the same reason and the identities pass to the limits. This proves the theorem. ∎

## 6. Two consequences for scalar questions

**The exact algebraic agreement.** Use the notation of [the subfield theorem](SUBFIELDS.md). Suppose $f$ has degree $d$ over $F=k(B)$ and monic minimal polynomial
$$
               t^d+c_{d-1}t^{d-1}+\cdots+c_0 .
$$
Choose $d$ equivalent summands of $V$ from the original diagram. Identify them with the first summand $S$ using distinguished isomorphisms. All those identifications are linear over the full hidden field, since it preserves their graphs. On $S^d$ the operator
$$
       (u_0,\ldots,u_{d-1})\longmapsto
       (u_1,\ldots,u_{d-1},-\textstyle\sum_{i=0}^{d-1}c_i u_i)
$$
has graph in $D[B]_2$ after transport back to $V$. Its agreement space with $f$ consists precisely of $(u,fu,\ldots,f^{d-1}u)$, of rank $r(S)=1/d$. Together with the upper bound on agreement from the subfield theorem this gives
$$
 \boxed{\quad\min_{\substack{G_b\in D[B]_2\\ b:V\to V}}
     \rho(G_f,G_b)=2-2/d ,\quad}
$$
using $1/d=0$ in the transcendental case. In that case every old total graph already has distance two. The field convention with the constant graphs $\mathbb Q_2$ adjoined is also covered, since the original matrix units remain present.

**A visible transcendental operator.** Repeatedly divide the first of two equivalent summands into two equivalent pieces and transport the division by the existing isomorphisms to all the others. This gives compatible matrix algebras $M_{2^n}(\mathbb Q)$ inside $A$, the embedding at each step repeating the old matrix in two diagonal copies after ordering the pieces. Let $T_n$ cyclically permute the $2^n$ pieces using these matrix units. Joining the two cycles to form the next one changes only the two last columns of the repeated matrix. Hence $\ell(T_{n+1}-T_n)\le2^{-n}$. The rank limit $T$ belongs to $A$.

For nonzero $P\in\mathbb Q[t]$ of degree $h$, the kernel of $P(T_n)$ has rank at most $h/2^n$. Indeed the ordinary cyclic permutation matrix acts as multiplication by $t$ modulo $t^{2^n}-1$ and the dimension of the kernel is at most the degree of $P$. Ordinary matrix rank divided by $2^n$ equals the diagram rank on these matrix units by rational elimination. Passing to the limit proves that $P(T)$ is bijective. Thus $T$ gives a copy of $\mathbb Q(t)$ in $A$.

It is not an invisible scalar. The projection onto the first original half is the diagonal projection onto alternating positions at every finer stage. Each $T_n$ interchanges the two parity projections, so $T$ does too. A distinguished operator preserving all input cuts must preserve every generated relation, in particular this first half. This proves the claimed distinction.

All proofs here are written arguments. The distinction between finite matrices in an abstract operator algebra and a finite-dimensional realization of the original Gaussian ranks is essential. The theorem gives the former.
