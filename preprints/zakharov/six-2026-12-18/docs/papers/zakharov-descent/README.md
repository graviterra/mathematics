# Shared affine relations in Zakharov's stabilization problem

**Status.** Dimension six remains open. The [Lean equivalence](FORMALIZATION.md) identifies failure with the existence of a critical array of size $L(6)+1\ge97$ over a prime limit field. The [new proof guide](exchange-criterion.md) covers reverse transfer, one-coordinate promotion, gluing on cancelling relations and the [trace test](trace.md). At maximal rational rank three, [two rational faces and coincident directions on the other two](centroid.md) are now excluded on the integral tetrahedron. The [17-label example](ratio-example.md) explains why irrational cancellations alone cannot finish the proof. The [doubled-triangle exclusion](triangle3.md) with middle-nine is still a written result in the algebraic setting.

## A replacement with one exceptional direction

The [exchange proof](escape.md#moving-the-obstruction-to-a-single-line) lets one keep an arbitrary terminal parent outside a family sharing a height covector. After fixing a direction to discard, it suffices to test the supports of comparisons for which no separating covector ignores that direction. This part is [checked in Lean](../../../TetraStereo/Combinatorics/ZakharovSixEscape.lean). The geometric arguments below have [partial Lean formalizations](FORMALIZATION.md#allowing-one-exceptional-terminal-direction). The ledger lists the inputs still needed for each one.

* At maximal rational rank three the [pyramid](escape.md) has at most 101 labels. At 100 only one middle table remains, and at 101 there are at most three. On the [tetrahedron](tetrahedron-binary.md), binary readings with nonzero height parts on all four faces force eight rational layers and give a replacement.
* In the integral $4\Delta_4$ simplex, an [irrational quartet of four pairwise intersecting active facets](quartet-cycle.md#removing-all-conditions-on-the-fifth-facet) with at least three labels per occupied site on their union is impossible above $L(6)$. The fifth facet needs no reading. The same note gives a [higher-dimensional example](quartet-cycle.md#an-exceptional-quartet-that-requires-changing-the-tables) that obstructs preserving the tables even after rescaling and permuting labels.
* For arrays invariant under [independent sign changes](signs.md) after affine change of coordinates, 96 is sharp in dimension six. No such symmetry is assumed in the original conjecture.

## What the mathematics and chemistry proofs add

The [directional test](directional.md) lets one keep a separating reading on some comparisons while replacing the readings on others. The [Lean proof using molecular cycle closure](WithSwitching.lean) gives the six-dimensional bound when the remaining patches can be matched. The [four-direction example](directional.md#a-cycle-of-four-directions) shows how this can succeed even when the same proposed row leaves a full-height comparison. In a hypothetical failure, [every sublist containing at least half the labels](WithFive.lean#L44) must contain an exposed comparison for each nonzero subspace of the heights.

Three further written arguments cover [permutations and affine switches](affine-switches.md), [perturbations in several directions](perturbation.md) and [mixed sums of nine-point prisms](mixed-prism.md). The last gives a replacement for aligned full prism fibers with arbitrary gaps.

## Remaining cases in dimension six

Write $N$ for a putative size above $L(6)$, so $N\ge97$. In the [spatial classification](spatial.md#coordinates-and-covers) the original exclusions of 1, 4, 5, 7 and 11 combine with [model 2](model2.md), [models 6, 9 and 12](spatial2.md) and [model 3, the cube](cube3.md) to leave two bounded models. A further projection onto a doubled triangle is possible separately. The bounds below use middle-nine.

| Full rational projection | Remaining case | Necessary condition |
|---|---|---|
| 3 | [Model 8, the tetrahedron](tetrahedron3.md) | $N\le115$ |
| 3 | [Model 10, the pyramid](pyramid3.md) | $N\le104$, or [$N\le101$ at maximal rank three](escape.md) |
| 3 | [Doubled-triangle quotient](quotient3.md) | $N\le107$ |
| 4 | [Doubled-triangle quotient](linear3.md) | $N\le105$ |
| 4 | [Other projections with two free coordinates](pairing.md) | At least four distinct directions |

### Replacements that use the overlap between faces

* On a [cube](cube3.md) the signed diagonal differences on any opposite pair of faces have the same sum. This transports rational readings between disjoint faces. An endpoint with rational exterior relations can then be filled separately by matching those relations.
* On a [pyramid](pyramid3.md#three-possible-interior-means) the upper and lower endpoint supports use disjoint private labels. [Two terminal sets with fixed entries](pyramid3.md#two-overlapping-terminal-sets-with-fixed-entries) can be solved together with arbitrary overlap.
* On a [tetrahedron](tetrahedron-glue.md) two rational faces and two active nonterminal faces with distinct primary directions suffice at any mass. Independent changes of two slope parameters make the common edge and all four endpoint planes rational at once. With all four faces active and $N>L(6)$, [coincident directions require a rational ratio, an isolated rational face and $97\le N\le101$](tetrahedron-glue.md#two-rational-faces-leave-only-an-isolated-face-at-97-through-101). The [coordinate promotion](centroid.md) now excludes that isolated case at maximal rational rank three. A [separate argument](tetrahedron3.md#gluing-face-readings-even-at-absent-corners) shows that a common covector giving a rational reading after a separate affine correction on each active face admits a single global correction when all four faces are active. A discrepancy at a missing corner would double up to sign around a cycle.
* When [one tetrahedral face is nonterminal](corners.md) and the other three are terminal, there is a replacement if the nonterminal face is active, all four corners occur and each corner on the nonterminal face has at least five labels. Rescaling the two unknown height coordinates absorbs the two coefficients of the last reading. There are [weaker corner tests](corners.md#which-corner-assumptions-were-used) as well.

The [three-level section theorem](section19.md) gives additional population tests in dimension four for a reading on a specified hollow three-dimensional projection. Twenty labels force the profile $6,8,6$. With nineteen labels and at least five at each end, the possibilities are $5,8,6$ and $6,7,6$ up to reversal.

The [local bound of 50](quotient3.md#a-uniform-bound-of-50) concerns a different setting, affine dimension five with full rational projection dimension two or three and no nonconstant binary rational reading. It is used in both the tetrahedron and the quotient bounds.

### Ways to replace an obstructing reading

* [Vary the directions](slopes.md). After eliminating private labels, an equation involving just two other directions becomes linear in the slopes. Arbitrarily long equations with one common index admit a reciprocal change of coordinates. Blocks of the two kinds can be joined along pairs of indices. A [separate theorem](slopes.md#a-version-with-no-normalization-of-the-primary-covectors) allows all primary scales and affine corrections to vary.
* [Change the labels of the readings](exchange.md). This solves both explicit quadratic examples. A deletion bound of three applies under the stated four-support and surviving-kernel hypotheses. [Doubling labels inside surviving comparisons](doubling.md) can recover that loss under a further capacity test.
* [Move a single scalar pairing](fourreadings.md). Under the four-support hypotheses with minimum deletion cost at least two, all three intersection types admit a one-entry variation keeping the old surviving row spaces. Only [finitely many parameter values](fourreadings.md#only-finitely-many-parameter-values-can-work) can give a hollow lift. The [seventeen-label example](switch.md) keeps eleven pairings and borrows a second reading from a neighboring facet to exclude a newly active comparison. A [general test for paired sites](switch.md#a-replacement-criterion-with-arbitrary-additional-labels) allows arbitrary additional labels under a condition on their surviving comparisons.
* [Use a single binary height on four lists](switch.md#when-a-single-binary-height-suffices-for-all-four-lists). With the common label and kernel hypotheses in the theorem, agreement of the binary counts at shared sites suffices even for larger surviving kernels. In the separated-pair case only sites on exactly two lists need checking.
* [Defer the private labels](model2.md#changing-the-reading-at-a-private-center). A comparison can be completed after the rest when its exterior relations are rational in the chosen frame. The [model 12 argument](spatial2.md#postponing-a-terminal-endpoint) gives a version that matches the exterior by affine dependencies. In the [exceptional rank-two case](triangle3.md#one-exceptional-reading-on-three-aligned-triangles) the last irrational slope can move because the exceptional equation has zero constant term before denominators are cleared.

## Three of the four population patterns are impossible

In a rational projection of an [admissible algebraic array](#what-must-be-proved) leaving two free coordinates, write $n(v)$ for the number of labels over site $v$. A full site has four labels. Suppose $m q=\sum_{i=1}^m v_i$ with occupied sites $v_i\ne q$. Count repetitions as separate summands. Every summand omitted from the middle column is full. These are the [four patterns](translated.md#precisely-what-is-left-by-these-tests) left by the initial height constructions.

| $n(q)$ | Summands below four | Conclusion without localization or independence |
|---:|---|---|
| 3 or 4 | One pair | Impossible by the [three-label proof](pair.md) or the [planar sum theorem](global.md#a-full-site-as-a-prescribed-mean) |
| 4 | One singleton | [Realized on a segment](translated.md#every-localized-center-on-a-segment) and [on overlapping triangles](global.md#a-parity-obstruction-with-three-parallelogram-centers) |
| 4 | Two triples | Impossible by [two adjacent coefficients](global.md#two-adjacent-central-coefficients) |
| 4 | One pair and one triple | Impossible by the [same polynomial argument](global.md#two-adjacent-central-coefficients) |

The coefficient proof uses many copies of the center, leaving a fixed real-rooted polynomial. A forbidden zero sum would be unavoidable unless two adjacent coefficients vanished. Rolle's theorem then forces an impossible multiplicity at zero. The three-label proof uses lattice-free polygons and a [finite check for one type of triangle](pair.md#type-1-triangles). These are written proofs without Lean verification.

**The remaining singleton.** For localized data the common table now works whenever every occurrence of the singleton pattern has [even denominator](singleton.md#all-even-denominators). Odd denominators admit [simultaneous parity tests](singleton.md#a-version-compatible-with-the-doubled-triangle) and a [three-color construction](orientation.md). For a family consisting solely of these singleton simplices, [rationalizing the linear readings first](frames.md) works with at most two distinct full corners per simplex, including arbitrary overlaps and weights. For more corners it suffices to control just the directions where regular corners have different spaces of readings. A [matching argument](global.md#changing-populations-at-private-singleton-corners) instead preserves total size for families with private singletons and at most three full corners per simplex. The original full center imposes different restrictions when its shape is a [parallelogram](singleton.md#restriction-when-the-center-itself-is-a-parallelogram) or [another trapezoid](global.md#a-singleton-opposite-a-full-trapezoid).

## Beyond localization

* [Eliminating readings and relations in either order](pairing.md) reduces an arbitrary two-coordinate projection to prescribed bilinear pairings and open conditions. The [smallest residual spaces](pairing.md#the-smallest-space-to-retain-is-computable) for the one-sided eliminations are computable and independent of the order. Empty residual equations give descent. On the [twelve-label obstruction](pairing.md#two-checks-and-a-minimal-obstruction), deleting any one of the twelve prescribed differences restores rational solvability of the pairing equations.
* [Gluing on maximal supports](patches.md) uses the comparisons that survive a first rational reading. A linear test detects when the remaining equations on shared sites split by the spaces of their readings. A [partial fraction identity](patches.md#when-extra-equations-are-unavoidable-in-this-construction) describes exactly when this construction needs extra equations. The test allows arbitrary means and unboundedly many directions under its stated overlap hypotheses.
* [Lattice translates of the full sites](global.md#translates-of-the-hull-of-full-sites) exclude many further sites and [force rationality](global.md#rationality-on-the-surviving-interior-translates) on the surviving interior restrictions.
* [Hollow covers](covers.md), [characters of the group of signed comparisons](characters.md) and [a parity test on all supports](parity.md) construct heights directly, including at unoccupied comparison means. The parity criterion is exact for the two specified shapes. The example of [three overlapping triangles](global.md#a-parity-obstruction-with-three-parallelogram-centers) shows why it is insufficient for general lifts.

The exclusions concern individual prescribed means. The constructions give simultaneous replacements under separate hypotheses. There is no proof here that every admissible array meets one of those hypotheses.

## Earlier constructions and dimension bounds

**A simultaneous lift in every dimension.** Suppose two coordinates remain free and the projection is [localized](replacement.md#the-projected-geometry). Every comparison using several projected sites has mean a designated center and uses only that center and the corners of its specified simplex. If each center carries at most two labels, [an admissible algebraic lift implies a rational hollow lift](balance.md) with the same projected sites and populations. The simplices may overlap arbitrarily. The proof chooses common heights using the multiplicities, rules out three kinds of [lattice-free triangles](exceptional.md), and [balances four supporting lines](balance.md#balancing-the-top-and-bottom-forces-integral-slopes) to eliminate the last quadrilateral. A [variant](balance.md#several-simplices-at-the-same-center) allows multiple representations of the same center under a lattice condition.

**Larger centers.** The [translated triangle construction](translated.md) allows up to four labels at the center whenever all its corners have at most three labels. It uses the same corner heights as the binary method, so the two tests can be applied separately at different centers in the same configuration. They also handle [every segment](translated.md#every-localized-center-on-a-segment). The exclusions above leave just the singleton pattern to handle beyond these tests.

**An inequality independent of localization.** For an occupied site $q$ and other occupied sites $v_i$ in such a two-coordinate projection, write $n(v)$ for the multiplicity. For all positive integers $b_i$ with $\sum_i b_i(v_i-q)=0$ we obtain
$$
\sum_i b_i(4-n(v_i))\ge\min(2,n(q))+\mathbf{1}_{n(q)=4}.
$$
The [initial inequality](balance.md#a-deficit-inequality-with-no-localization-assumption) and [full-center improvement](global.md#a-full-site-as-a-prescribed-mean) allow dependent sites. At a triple center [equality requires two triples](pair.md#sharp-deficit-at-a-three-label-center), as in the [nine-label prism](balance.md#why-the-right-side-stops-at-two). At a full center equality requires a singleton or three triples. The prism also suggests [a parity construction](balance.md#a-different-lift-for-triples-by-parity) even for some comparisons with unoccupied means.

**A geometric exclusion.** In any rational projection leaving two free coordinates, a *site* is a distinct projected point, and a *full site* carries four labels. [No occupied site lies in the convex hull of other full sites](full.md). The proof works for arbitrary rational convex coefficients. It uses the [planar sum theorem from the mathematics repository](https://github.com/graviterra/mathematics/blob/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/reflections-2026-12-16/plane/README.md#two-directions-with-arbitrary-shapes) and a polynomial argument for repeated trapezoids.

**A sufficient condition for descent.** In any dimension, consider a projection with two free coordinates. Suppose exactly four distinct directions occur on the maximal supports that fail the projected test. Split the directions into two pairs. If the labels shared across this split have at most **three independent rational affine relations** in the projection, all the labels can be realized over the rationals. This works even for an irrational cross-ratio. A precise rule for assigning the remaining supports to the two sides appears below.

The same conclusion holds for arbitrarily many free coordinates when every maximal active support has deficiency at most one. There is also a [four-subspace theorem](four.md) for higher deficiencies. The [two-coordinate calculation](pencil.md) describes exactly when a stronger simultaneous rank requirement forces a loss of rank.

**The threshold is sharp for keeping prescribed local rows.** With the same irrational cross-ratio, [sixteen labels allow descent](example.md) and [twelve labels force a square root of $-3$](rigid.md). The latter construction works from dimension five onward. Keeping the projected labels and changing the local rows gives a rational replacement. With no bound on the number of supports, [even one prescribed binary row per maximal active support can encode arbitrary polynomial equations](universality.md).

**Dimension six remains open.** The following bounds are necessary for a hypothetical algebraic configuration of size $N>L(6)$, classified by the affine dimension of its full rational projection. They are written results using cited lower-dimensional inputs, including finite counts. The [formalization ledger](FORMALIZATION.md#geometric-implications) lists the individual implications checked in Lean and their remaining hypotheses.

| Projection dimension | Free coordinates | Without middle-nine | With middle-nine |
|---|---:|---|---|
| 2 | 4 | [Doubled triangle](triangle2.md#excluding-106-and-107-labels), $97\le N\le105$ | [Excluded](triangle3.md) |
| 3 | 3 | [Spatial models](tetrahedron.md#a-bound-independent-of-the-middle-nine-lemma), $97\le N\le144$ | [Tetrahedral bound](tetrahedron3.md), $N\le115$ |
| 4 | 2 | At least four directions | Also $N\le105$ for a [doubled-triangle quotient](linear3.md) |

The right column also uses the [written middle-nine lemma](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/zakharov/reflections-2026-12-16/lower16/MIDDLE_NINE.md). Its finite checks were replayed with assertions enabled. With that input a failure with more than 115 labels would require projection dimension four without a doubled-triangle quotient. If exactly four directions occur, every two-pair split requires at least four shared relations and the field condition below. The unrestricted value of $L(6)$ remains undetermined.

## Three tests that allow the witnesses to change

1. **Solve for different local rows.** For a fixed rational projection and two free coordinates, [the finite test](quotient.md#how-to-let-the-local-rows-change) decides whether a rational hollow lift exists when there are at most four maximal active supports. All smaller supports contribute linear equations and nonzero minors after choosing their rows. At most one scalar parameter remains in the coefficients of the linear equations. In the more restricted six-dimensional problem with a full rational projection of dimension four, distinct sites, four prescribed gains in distinct directions on the four maximal supports and no additional kernel equations, [a failure forces four concurrent projective lines](quotient.md#distinct-projected-sites-with-or-without-a-common-label). The [thirteen-label example](quotient.md#a-six-dimensional-obstruction-with-no-repeated-projected-sites) realizes that obstruction yet has a rational lift with new rows.
2. **Choose heights from the numbers of labels.** The [capacity construction](replacement.md#a-construction-using-one-last-coordinate) works with any number of free coordinates when the capacities suffice. The [localized theorem](balance.md) proves sufficiency for two free coordinates and at most two labels per center. The method does not require the original height readings to agree on any overlaps.
3. **Use repeated sites to control the directions.** If each site on the relevant supports carries at least three labels, [binary levels force at most two determinant classes at a support](fibers.md). An exceptional quartet has a quadratic cross-ratio and two complementary paths. [Reassigning the levels](fibers.md#replacing-the-readings-on-an-exceptional-quartet) works on a quartet with independent shared sites when these are all the maximal active supports. [Rescaling around cycles](cliques.md#replacing-the-levels-around-cycles) extends this to five and gives a linear test for dependent sites. With [six or more pairwise intersecting representatives of distinct directions](cliques.md), one projective change makes all those directions rational. If they represent every required direction, descent follows.

For the pairwise intersecting quartet with dependent shared sites, a [further test using signed determinants](macro.md) gives a replacement when zero, one or all four specified equalities hold, and a population restriction when two hold.

These statements concern admissible arrays. The decision procedure itself accepts an arbitrary rational projection. Its finite lists can be large, and a decision for one projection does not give a uniform existence theorem.

## What must be proved

In [Zakharov's Conjecture 1.6](https://arxiv.org/pdf/2002.09892#page=4), $w(p,d)$ is the largest size of a subset of $\mathbb F_p^d$ on which every zero sum of length $p$ with repetitions is constant. The proposed eventual value $L(d)$ is the largest number of vertices of a rational polytope of dimension at most $d$ with no integer affine combination of the vertices of a positive-dimensional face in its relative interior. The whole polytope counts as a face.

The [GitHub theorem through five](https://github.com/graviterra/mathematics/blob/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/2026-12-15/lean/TetraStereo/Combinatorics/FiveStable.lean) and its [explicit cutoff](https://github.com/graviterra/mathematics/blob/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/threshold-2026-12-16/lean/TetraStereo/Combinatorics/ShortExactResult.lean) supply the lower-dimensional cases. No exact value for $L(5)$ is needed here.

Use [Kryeziu, Proposition 2.5, equation (8), and Lemma 3.1](https://arxiv.org/pdf/2612.26343#page=7). For $K=\overline{\mathbb Q}$ take a row space $V\le K^N$ of dimension at most $d+1$ containing the constant row. Put

$$
V_J=V|_J,\quad B_J=V_J\cap\mathbb Q^J,\quad
e_J=\dim_K V_J-\dim_{\mathbb Q} B_J .
$$

Call $V$ admissible when on no $J$ of size at least two are there $x\in\mathbb R^J$ strictly positive and $z\in\mathbb Z^J$, both of sum one, with $b(x-z)=0$ for every $b\in B_J$. This is equivalent to the integral-row formulation in that paper. Indeed $B_J\cap\mathbb Z^J$ is saturated, so a basis extends to a basis of $\mathbb Z^J$. If the pairings with $x$ on the first basis are integral, prescribe them there and prescribe zero on the remaining rows to find $z$. The constant row gives its sum. Rational linear feasibility allows $x$ rational as well.

The maximal $N$ for admissible $V$ is $W(d)=\limsup_{p\to\infty} w(p,d)$. The maximum for rationally based $V$ is $L(d)$. As $w(p,d)\ge L(d)$ eventually, the remaining task is to turn an admissible system of $N$ labels into **some** rational one of the same size and dimension at most $d$. Preserving chosen rows is a sufficient strategy. Failure of this strategy alone cannot disprove the conjecture.

## Convert the local conditions to dimensions of images

Choose rational rows $P$ in $V$ including the constant row, and complete to a basis of $V$ with $e$ rows $Y$. View the matrices as maps on columns. A support $J$ is **active** when $|J|\ge2$ and there are $x,z$ as above agreeing on $P|_J$. Only active supports need further attention.

Identify vectors on $J$ with vectors on all labels by extending by zero. Define rational spaces

$$
D=\ker_{\mathbb Q}P,\quad D_J=D\cap\mathbb Q^J,\quad
E_J=\ker_{\mathbb Q} B_J,\quad
Z_J=\{v\in D_J:Yv=0\}.
$$

Then $Z_J\subset E_J\subset D_J$. Write $g_J=\dim B_J-\operatorname{rank}P|_J$. Admissibility gives $g_J\ge1$ on active supports. On extending scalars to $K$,

$$
\operatorname{rank}(Y|_{D_J})=g_J+e_J,\qquad
\operatorname{rank}(Y|_{E_J})=e_J. \tag{1}
$$

Indeed the ranks are the respective increases in row rank when adjoining $Y|_J$ to $P|_J$ and to $B_J$. In particular $e_J<e$ on active supports. If $I\subset J$ then $B_J|_I\subset B_I$, giving $E_I\subset E_J$.

Take $Z=\sum_{J\ {\rm active}} Z_J$, set $T=D/Z$ and denote the quotient by $\pi$. We can also take $Z=D\cap\ker Y$ when we do not need the support calculation below. The given $Y$ factors on $D$ through $T$. Seek a rational map $f:T\to\mathbb Q^e$ for which, on every active $J$,

$$
\operatorname{rank} f(\pi D_J)\ge g_J+e_J,\qquad
\dim f(\pi E_J)\le e_J. \tag{2}
$$

Here the first rank means the dimension of the displayed image. It can be enforced by retaining a nonzero minor from (1) for each $J$.

**Lemma.** Such an $f$ gives a rational admissible configuration in the original dimension.

**Proof.** Extend $f\pi$ from $D$ to a rational matrix $Y'$ on all labels by extending a basis. Since $E_J$ has codimension $g_J$ in $D_J$, (2) forces the map from $D_J/E_J$ to $Y'D_J/Y'E_J$ to be injective. Hence $\ker Y'\cap D_J\subset E_J$. Equivalently the rows of $(P,Y')|_J$ span every row of $B_J$. This argument persists over the reals. Every violation for $(P,Y')$ would have an active support and would contradict the original admissibility there. $\square$

For the upper bounds in (2), put $A_J=\langle Y E_J\rangle_K$. Group equal nonzero $A_J$ and impose one upper bound on the sum $H_i$ of their $\pi E_J$, with bound $\dim A_J$. These stronger grouped conditions still hold at the original matrix. Zero targets cost nothing since $E_J=Z_J$ then. One may discard any automatic upper bound, for instance if $\dim H_i=\dim A_J$. The lower bounds are retained throughout.

This construction works with arbitrarily many free coordinates. The [four-subspace theorem](four.md) now applies whenever at most four upper bounds remain. In particular a nested family does not need separate counting when the members have the same image space. If $e=2$, every active $J$ has $e_J\le1$. More generally suppose **each inclusion-maximal active support has $e_J\le1$**. Then every nonzero $A_I$ is a line and equals the line of any maximal active support containing $I$. This follows from $E_I\subset E_J$. Thus only maximal supports are needed to form the sums $H_i$ and $Z$. This conclusion also explains the role of the terminal sets in [Kryeziu, Lemma 3.9](https://arxiv.org/pdf/2612.26343#page=13).

## Read a cut directly from the labels

Use the local choice $Z=\sum Z_J$. Partition the maximal active supports into two classes. Group the nonzero directions on just one side each. A maximal support with $e_J=0$ can be assigned to either side. Let $S_1,S_2$ be the unions of the labels on the two sides, $R=S_1\cap S_2$, and $H^{(1)},H^{(2)}$ the sums of the grouped subspaces on the respective sides. Under the maximal deficiency assumption,

$$
H^{(1)}\cap H^{(2)}\subseteq \pi D_R,\qquad
\dim \pi D_R\le |R|-\operatorname{rank}P|_R. \tag{3}
$$

Indeed representatives $v_i$ of a common class are supported on their respective sides. Write $v_1-v_2=z_1+z_2$ by dividing the generating $Z_J$ between the sides. The adjusted representative $v_1-z_1=v_2+z_2$ belongs to $D_R$. This is why the support calculation uses a sum of local kernels. Quotienting by all global relations in this step could identify disjointly supported vectors.

**Consequence.** If there are at most three directions, rational descent follows. With four directions, split two against two. Whenever the right side of (3) is at most three for even one such split and one assignment of the zero targets, the [cut theorem](four.md) and (2) give descent. Otherwise a counterexample still requires the nonlinear minor factor of that theorem. In particular each two-against-two split would have to share at least four independent affine relations after accounting for the local kernels.

With two free coordinates another necessary condition is obtained by instead taking $T=Y(D)\subset K^2$, using the global kernel. Normalize the four directions to $0,\infty,1,t$. Write $H_i=D_i' v_i$ in the standard representatives $v_i=(1,0),(0,1),(1,1),(1,t)$ respectively. The [four-direction calculation](pencil.md#four-directions-with-complete-freedom-to-move-the-lines) shows that failure requires $t\notin\mathbb Q$ and

$$
\alpha\,\mathbb Q(t)\subseteq \bigcap_i D_i'\qquad\text{for some }\alpha\ne0.
$$

This excludes many irrational cross-ratios without requiring a common change of basis over the rationals. It also explains why the [abstract quadratic obstruction](pencil.md#an-exact-quadratic-example) is serious. It forces a rank loss in a specific subspace. The lower rank tests in (2) may still survive, and a different choice of labels remains possible.

## More than four conditions

There are two useful ways to reduce the number before using the theorem. The following arguments preserve any finite list of polynomial nonvanishings true at the original map. They concern just the upper rank bounds, with the lower bounds included among the nonvanishings.

* **Delete a subspace with little overlap.** Let $U=H_i\cap\sum_{j\ne i}H_j$. If the original map takes a rational basis of $U$ to $K$-independent vectors, one may delete $H_i$ while solving the other conditions. Indeed choose a complement $L$ to $U$ in $H_i$. On $L$ write the original images as combinations of the images of the basis of $U$ and at most $a_i-\dim U$ extra target vectors, where $a_i=\dim_K\langle YH_i\rangle_K$. Promote the coefficients and extra vectors to free variables. This extends any map on the sum of the other spaces, since $L$ meets that sum trivially, and the upper bound holds identically. Extend freely on a remaining complement. In the product of open conditions one coefficient in these variables is nonzero at the original map on the other spaces. Retain it during that smaller problem, then specialize the free variables rationally.
* **Split along an independent interface.** For a partition of the conditions put $T_1,T_2$ equal to the two sums and $U=T_1\cap T_2$. Again suppose a rational basis of $U$ maps to $K$-independent vectors. If the two problems separately preserve arbitrary finite lists of nonvanishings, so does their union. Complete the original image basis of $U$ to a target basis by fixed rational coordinate vectors. Using the same extra vectors on each side gives invertible matrices $G_1,G_2$ near the original maps, in the sense of nonzero determinants. Multiply the second map by $G_1G_2^{-1}$ to make them agree. At the original maps this multiplier is the identity. Pull the open conditions back through this formula, clearing denominators and extending freely outside $T_1+T_2$. A nonzero coefficient in the free variables must survive. The two rational specializations can be made successively. For a polynomial $F(X_1,X_2)$ nonzero at the original maps, expand $F(X_1,Y_2)$ in a rational basis of the finite span of its coefficients in $K$. Preserve one rational component nonzero at $Y_1$. Then $F(X_1',X_2)$ is rational and nonzero at $Y_2$, as needed.

A dependence over $K$ on the interface can obstruct this last construction even for two rational basis vectors. Matching only the dimensions of their images does not match their relation.

## What remains

For the first possible failure in dimension six, take $N=W(6)>L(6)$. The affine dimension is six by stabilization through five. The full rational projection has dimension $h\ge1$ since otherwise the constant row test fails on all labels. It cannot have dimension one, since the normalized segment then has two consecutive levels and $N\le2L(5)\le L(6)$. One free coordinate always descends by (1)–(2), leaving ranks $2,3,4$ before the geometric arguments.

The [triangle](triangle.md) and [spatial](spatial.md) arguments, refined in [the full rank-two exclusion](triangle3.md) and [the new spatial bounds](#remaining-cases-in-dimension-six), remove rank two and restrict rank three using middle-nine. In rank four there are two free coordinates, so the maximal-support theorem applies directly, and the [triangle quotient bound](linear3.md) applies when such a quotient exists. It remains to exclude all the residual arrangements, including systems with many interacting directions. In higher dimensions the maximal deficiencies may also exceed one. No bound here establishes that every extremizer admits a successful split, or that a configuration failing these sufficient tests has a rational replacement of the same size.
