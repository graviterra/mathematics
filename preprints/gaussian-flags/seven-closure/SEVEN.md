# The seventh flag closes over the rationals

**Theorem (written proof).** For the seven nonzero binary linear readings of three fair bits, there is a mass-one rational linear structure with signed Gaussian flags, equivariance under binary changes of basis, the nested covariance law, and exact disjoint independence for every finite rational matrix construction. Both signs of the full flag are common to every frame. For the changes of coordinates in [the one-flag criterion](previous/GLUING.md) the resulting flags satisfy
$$
                   G=XTXP,\qquad TG=G,\qquad
                   1-\langle G,TG\rangle=0.
$$
The underlying space is a genuine $\mathbb Q$-vector space. The dimensions here are normalized real ranks of distinguished subspaces, as in [Definitions 2.1, 4.1 and 5.2 of *Shtukas over Spec Z*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=4). The proof constructs this restricted model directly. It does not use the general existence assertion of that paper.

## 1. What a reading means

Use bit units. In $D=\mathbb F_2^3$ let $p,q,r$ be the coordinate readings. A positive singleton is indexed by a nonzero vector $i\in D$. A negative singleton is indexed by a nonzero covector $u$, with surviving plane $\ker u$. In a binary basis $b_1,b_2,b_3$ with dual $u_1,u_2,u_3$ the desired scores are
$$
                       A_i,\ -A_i\quad(1\le i\le3)
$$
with $A_i$ independent standard Gaussians. This is a statement about a splitting within each frame. No simultaneous classical joint random variable on all seven points is required.

A weighted flag on $D$ is given by a basis with real weights. Each strict drop in the sorted weights specifies a prefix subspace. Bases giving the same weighted chain represent the same input. For a disjoint-support statement fix one shared decomposition $D=A\oplus B\oplus C$. Extend an $A$-chain using weight zero on $B\oplus C$, and a $B$-chain using zero on $A\oplus C$. This specifies the complementary directions for negative weights as well. A common chain on a smaller support is tested there before the common zero extension. A cut at threshold $t$ means the upper step including equality.

## 2. Two different scales

Take $N=n$ and $m=2n^4$. For each of $m$ slots use the exterior algebra of a free rank-three module over $\mathbb Z/2^N\mathbb Z$. A positive reading counts presence of a lifted vector in a basis monomial, a negative reading counts omission of the corresponding direction, and the centered sign sums are divided by $\sqrt m$. The [exterior construction](DIGITS.md) defines the cuts without a choice of monomials in the other coordinates.

On the one hand any fixed nonzero integer loses at most its 2-adic valuation divided by $N$ in normalized length on a single copy of the ambient module. On the other hand two choices of lift of the same binary label have symmetric cut distance at most
$$
              (N-1)2^{-m}\binom m{\lfloor m/2\rfloor}
              \le 1/n.
$$
The last inequality uses the [checked binomial estimate](lean/TetraStereo/Combinatorics/SevenClosure.lean). The estimate holds simultaneously at every threshold. It follows from expanding a basis change congruent to the identity modulo two. A term using $N$ changed slots vanishes. Gaussian fluctuations occur on the much larger scale $\sqrt m$.

This is the connection missing from [the transport argument](previous/SEPARATION.md). A change of basis can act very differently on individual vectors while carrying a filtration to the same limiting filtration. The estimate controls only the images of the indicated cuts. It makes no claim that two transport matrices approach one another.

## 3. Realize the group and the space

Write $\Gamma=\mathrm{GL}(D)$, of order $7\cdot6\cdot4=168$. To obtain literal operator relations take a direct sum of 168 copies of the stage module in [DIGITS](DIGITS.md). In summand $h$ use the cuts of $h^{-1}$ applied to the requested input, with the contragredient rule on covectors. Use the same convention on weighted flags. Left permutation of the summands gives an exact action on this module. Normalize length by $N\cdot168\cdot 8^m$.

Apply [the function-space construction](REALIZATION.md) to this sequence. The hats of these cuts are rational subspaces, and the action is by rank-preserving rational linear maps. All operations and finite identities that hold up to vanishing normalized length now hold exactly. In particular an adapted choice of lifts can be made separately to verify each identity. The vector space, ranks and flags are fixed once and for all.

For any common finite grid in one binary frame take the stage spans of its rectangular bins in a single lifted basis with its exact dual. Their hats split the space as a direct sum. The lift estimate identifies both signs of each axis with those originally assigned. By the central limit theorem the ranks of these rectangles are products of standard Gaussian probabilities. The same proof works for any two weighted chains since two flags over $\mathbb F_2$ admit a common adapted basis with possibly different orders. It gives a joint Gaussian law and the dot product of the two weight lists in that basis. On a common chain this is exactly the entropy covariance in bit units. Nonzero lists have continuous laws, so monotone limits of cuts from below give the inclusive cuts by equality of ranks. The integrability conditions follow from the Gaussian second moments. A zero list uses the literal zero-score flag.

## 4. Sums and independence

[Lean verifies the continuous rectangle formula and its independence of the chosen frame](FORMAL.md#what-determines-the-sum-of-two-continuous-flags). The metric comparison against arbitrary test flags below is a written argument.

Within any one frame the flag sum $\boxplus$ adds the scores. For finite grids this is the two-flag splitting formula. For general weights truncate and round the scores in mean square, or equivalently use the order ideals of rectangles approaching the upper half-space. Boundary strips have vanishing probability for nonconstant totals. In the constant case the summed score is exactly constant. The metric midpoint justification against arbitrary test flags is given in [the grid argument](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/absolute-independence/REDUCTION.md#1-interpolation-in-the-rank-lattice). Its proof uses the rank identities verified in [REALIZATION](REALIZATION.md).

In particular the sums of any two independent points in a plane represent weights $(1,1,0)$ on that plane and its complement, independent of the choice of those points. All three such sums on a line coincide. The analogous negative statement holds. The two full totals are the intrinsic exterior degree flags. The sign opposite a coordinate is also recovered by adding the other two positive coordinates to the negative total. These are exact equalities of flags. Disjoint addition follows in an adapted basis. Scaling and common shifts of weights have their direct score meanings.

[The independence proof](INDEPENDENCE.md) establishes
$$
             \dim(S_0\boxtimes S_1)=\dim S_0\dim S_1
$$
for arbitrary finite constructions in disjoint linear blocks. In particular it covers the entire signed plane against its outsider. This check is essential because equal scalar pair laws alone would leave higher intersections undetermined.

## 5. The two paths

Let $S$ swap $p,q$, let $T$ swap $q,r$, and let $X$ send $p$ to $p+q$ and fix $q,r$. Take their exact actions from §3. Set $P=P_p,Q=P_q,R=P_r$. Then $XP=P_{p+q}$, $TXP=P_{p+r}$, $STXP=P_{q+r}$ and $X$ fixes this last flag. The two braid identities and the involutions hold on the whole space. Thus the seed hypotheses hold by §§3–4. Finally
$$
                XTXP=P_{p+q+r}=TXTXP.
$$
In an individual summand lift the binary shear to the integral involution $Xp=-p-q$, $Xq=q$, $Xr=r$. The two words give $XTXp=p+q-r$ and $TXTXp=p-q+r$. Negating both gives the representatives $-p-q+r$ and $-p+q-r$ used in the replay. Negation leaves the exterior inclusion flags unchanged. The difference of these representatives is twice a vector. The lift estimate is precisely what makes their upper cuts agree in the limit. Permuting the 168 summands implements the exact group action without assuming that a choice of integral lifts is a group homomorphism.

This solves the seven-reading problem in a rational rank geometry. The model has **mixed-characteristic finite stages**. It does not exhibit a sequence of finite-dimensional vector spaces over $\mathbb Q$ with the same rank limits. The [finite first-layer obstruction](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/nested-geometry/LAYER.md) still applies in its own setting.
