# When does the observation keep a symmetry the molecule has lost?

**Michael J Reale, Ph.D.** (Graviterra) and **ChatGPT Astra**

[Fixed-length networks](network.md) · [Hydroquinone model](hydroquinone.md) · [Rotate the eight-site framework](eight-witness.html)

A symmetric contact map can come from an asymmetric geometry. Suppose that every covalent length is fixed, a specified observation must remain symmetric and each unwanted geometric symmetry can be broken individually. Can one deformation break them all?

**Exactly when one algebraic component of the allowed distance tables permits every required loss.** The order of the operations matters. Impose the observation and all geometric restrictions on real placements first. Then find the polynomial identities of the resulting distance tables near the reference. Factoring the bond equations alone can give the wrong object.

A test on idealized hydroquinone exhibits the distinction at a single error radius. With a 2.90 Å contact cutoff, holding every bond angle fixed changes whether the limiting radius of 0.3127 Å² is attained. Both models have the same supremum.

## One realization, three equivalent tests

Let $p$ be a placement of a finite set of sites in $\mathbb R^3$. Allow an arbitrary bond relation, including fused or bridged rings. A legal placement $q$ is injective, agrees with $p$ on the length of every bond and satisfies a further predicate $A(q)$. Write $D_{ij}(q)=\|q_i-q_j\|^2$. A geometric symmetry is a site permutation preserving the complete distance table. This permits reflections and ignores ambient isometries acting trivially on the sites. We can restrict attention to permutations of the bond graph.

Let $W(q)$ specify the desired observation. For example, for pair readings $O_{ij}$, take $W$ to require every graph permutation preserving $O(p)$ to preserve $O(q)$. This permits extra observed symmetries. Exact equality of the two observed groups can instead be imposed in $W$. Let $B$ be the finite set of permutations to eliminate geometrically. For total loss among graph permutations, take every nonidentity automorphism, including those that already fail at $p$. To describe genuine destruction, at least one member of $B$ must preserve the metric at $p$. To speak of a nontrivial observed symmetry surviving, also require such a symmetry in the reference observation.

Define $I$ to be the ideal of real polynomials in the ordered distance variables $X_{ij}$ that vanish on **all** legal $W$-placements sufficiently close to $p$. The neighborhood may depend on the polynomial. For a minimal prime $P$ over $I$, set

$$
F(P)=\{g:\ X_{g i,g j}-X_{ij}\in P\ \text{ for every }i,j\}.
$$

The following statements are equivalent.

1. Every neighborhood of $p$ contains a legal $W$-placement at which every member of $B$ fails geometrically.
2. Some minimal prime $P$ over $I$ satisfies $B\cap F(P)=\varnothing$.
3. The following polynomial does **not** belong to $I$.

$$
\prod_{g\in B}\left[\sum_{i,j}(X_{g i,g j}-X_{ij})^2\right].
$$

Each factor vanishes exactly when its permutation preserves the metric. A zero product on every nearby allowed placement means that at least one symmetry must always remain. Which one remains can vary with the placement.

For the stronger statement that the observation and all losses persist on relatively open neighborhoods arbitrarily close to $p$, replace $W$ by its interior relative to the legal placements. This works because each geometric failure is open and there are finitely many tests. If $W$ is already locally stable at $p$ on legal placements, only geometric feasibility remains to be checked.

Lean proves [the local, open and entire-group versions](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorSurvival.lean) and [the product test](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorProduct.lean). The underlying [filter criterion](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorKernel.lean) also allows a fixed family of tables in place of the local problem.

## One set of identities determines every possible surviving group

For a fixed observation rule we can answer all the symmetry questions from one ideal. This formulation uses no observation constraint when forming the ideal and needs no prime decomposition. Start with **all** legal placements near $p$. Record the squared distances $D$ together with equality indicators between the readings at any two ordered site pairs $x,y$,

$$
Y_{x,y}(q)=\mathbf 1[O_x(q)=O_y(q)].
$$

The readings can be discrete, continuous or discontinuous. Only equality within each placement is used. Let $J$ be the ideal of polynomial identities of these joint records. Write $\Delta_B$ for the product of geometric defects above, using only the distance coordinates.

For any polynomial $f$ in both kinds of coordinates, the following identity specifies the ideal of the records after all the geometric losses.

$$
J_{\mathrm{after}}=J:\Delta_B
=\{f:\Delta_B f\in J\}.
$$

Indeed, at any position where an unwanted geometric symmetry remains, $\Delta_B$ vanishes. At every other position it is nonzero, so $\Delta_B f=0$ forces $f=0$. The argument works pointwise for all sufficiently nearby legal placements. A single multiplication suffices because $J$ is the vanishing ideal of actual real records.

For the permutation $g$, write $g(i,j)=(gi,gj)$. Its observed symmetry indicator is the polynomial

$$
a_g=\prod_x Y_{gx,x}.
$$

Given a candidate group $G$ and any subset $H\subseteq G$, form

$$
c_H=\prod_{g\in H}a_g\ \prod_{g\in G\setminus H}(1-a_g).
$$

On each joint record $c_H=1$ exactly when the surviving observation group within $G$ is **exactly** $H$. Take $G$ to be the automorphisms of the bond graph and $B=G\setminus\{1\}$. Then

$$
\boxed{\ H\text{ occurs arbitrarily close with trivial metric symmetry in }G
\iff \Delta_B c_H\notin J.\ }
$$

This recovers the entire family of attainable observed groups using the same $J$. Testing individual permutations alone loses the information about which ones occur together. To ask for retention of $H$ while permitting additional symmetries, use only $c=\prod_{g\in H}a_g$. For either selector $c$, survival is inevitable whenever the geometry breaks, with genuine witnesses of that loss, exactly when

$$
\Delta_B\notin J\quad\text{and}\quad\Delta_B(1-c)\in J.
$$

The first condition excludes the vacuous case. These tests also apply on the whole legal family by taking identities valid everywhere. The equality indicators need not be polynomial functions of the atomic coordinates. They are entries of the joint record. Computing its ideal can be difficult for an arbitrary instrument.

Lean verifies [the quotient](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorJoint.lean#L42), [exact-group selection](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorJoint.lean#L145), [possible and inevitable retention](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorJoint.lean#L162) and [the arbitrary ring theorem](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorJoint.lean#L174).

## Can it survive, or must it survive?

Use the same product $\Delta_B$ twice. Let $I_+$ be the identity ideal for legal placements satisfying $W$, and $I_-$ the one for legal placements violating it. Write a 1 where $\Delta_B$ lies **outside** the corresponding ideal. The two bits classify the experiment.

| Satisfies $W$ | Violates $W$ | Outcome |
|---|---|---|
| 0 | 0 | The requested geometric loss cannot occur. |
| 1 | 0 | It can occur and the observation must survive. |
| 0 | 1 | It can occur and the observation must fail. |
| 1 | 1 | Both outcomes occur. |

For a local test, occurrence means in every neighborhood. Necessity means every sufficiently close legal placement with the requested loss has the indicated outcome. The global version ranges over all legal placements with the same bond lengths. The existence clause separates unavoidable survival from rigidity. The [two-sided tests](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorNecessity.lean) also allow one to restrict attention to a supplied family of motions.

## Why the components describe real witnesses

A component here is specified by a minimal prime of the local identity ideal. It need not be a connected path of conformations. There is a potential difficulty in passing from polynomial identities to actual real structures. The proof addresses it directly.

Choose a minimal prime $P$. Demand nonvanishing of each polynomial outside $P$ on the allowed real tables. Every finite list of these demands can be met arbitrarily near the reference. Otherwise their product belongs to $I$, contradicting primality of $P$. Refine the resulting filter to an ultrafilter. Its identity ideal is prime, contains $I$ and lies inside $P$, so minimality gives equality. Every finite list of zero and nonzero tests prescribed by $P$ thus occurs together on actual allowed tables arbitrarily close to $p$.

Apply this to all permutation differences. Each $F(P)$ occurs as the **exact** metric symmetry set of some arbitrarily close allowed placements. Conversely every symmetry set occurring arbitrarily close contains at least one such $F(P)$. This gives the first two tests above. The conclusion concerns finite simultaneous tests. No single point is required to realize infinitely many nonvanishing conditions.

The proof is in [realize_prime and simultaneous](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorPrime.lean) and [attain, criterion and below](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorKernel.lean).

## What separate experiments can tell us

* **One component.** If $I$ is prime, individual breakability suffices. For a supplied real analytic family on an open connected parameter domain, its local ideal is prime. If the reading is locally unchanged, there is an open dense set of directions in parameter space along which every required loss holds for every sufficiently small nonzero step of either sign, provided each loss occurs somewhere in that family. The straight line is in parameter space. See [analytic primeness](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorAnalyticPrime.lean) and [the arc theorem](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorArcResult.lean).
* **A persistent analytic observation.** If both the geometric and observed tables vary analytically on the same nonempty connected open parameter domain, a nonidentity observed symmetry survives on an open region of geometrically asymmetric states precisely when each nonidentity geometric candidate fails somewhere and one fixed nonidentity candidate preserves the observation throughout the family. The initial question allows the observed permutation to vary from point to point. See [Chart.survival_iff](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorAnalyticComparison.lean).
* **A lower bound from failure.** Suppose $m$ losses cannot occur jointly but deleting any one makes the others possible. There must be at least $m$ distinct minimal primes. For each omitted permutation a component forces exactly that one among the $m$. See [private_components](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorProduct.lean).
* **A concrete obstruction.** In the eight-site, 18-bar framework each of two flips can break while the contact panel stays the same. No sufficiently close placement breaks both. The panel uses a squared cutoff $9/2$ and tolerates independent errors up to $1/4$ near the centre. The identity ideal has exactly two minimal primes, each forcing the opposite flip. This is a braced mathematical framework. See [the panel](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorEightPanel.lean), [the failures](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorEight.lean) and [exact_two](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorEightPrimes.lean).
* **Several samples.** Give each of finitely many addressed placement slots $j$ its own condition $W_j$. The slots jointly break every member of $B$ exactly when one can select a minimal prime $P_j$ for each slot with $B\cap\bigcap_j F(P_j)=\varnothing$. Each slot can use a different placement within the same arbitrarily small neighborhood. When $B$ consists of all nonidentity graph automorphisms preserving $D(p)$, with the reference as anchor and the complete tables as queries, this also prices exact group recovery for every compatible hidden marking under the common matching test. That test asks whether a single marking-preserving relabelling works across all addressed copies. The count is of placement slots. Distances by themselves do not supply the matching test. See [samples_iff](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorCover.lean) and [budget_iff](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorDecode.lean).

## A construction for every network with a terminal site

At an injective reference with $n\ge4$ sites and one singly bonded terminal site, fix all bond lengths. Calibrate at most $n^2$ positive distance thresholds from the distinct reference distance levels alone. Moving only that site arbitrarily little can destroy every nonidentity metric permutation. The threshold readings retain **exactly** the original metric permutation group, even under a uniform positive error bound and throughout nearby regions relative to the length constraints. Intersecting both sides with any candidate set gives the corresponding restricted result.

The construction separates distinct distance levels while leaving room for small perturbations. Moving a terminal hydrogen on its sphere is allowed in the length model. Fixed angles, steric restrictions and energetic accessibility require additional analysis. See [full_bank](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorLeafExact.lean).

## A sharp boundary for a fixed instrument

Suppose each continuous reading $d_i$ is independently perturbed by at most $r$. A cut at $t$ reports near when the perturbed reading is strictly less than $t$. All cuts on one slot see the same perturbed value. Assume the required comparisons agree at the reference. Among the slots compared with a distinct slot, let $m$ be the minimum reference distance to any cut. For finite nonempty sets of active slots and cuts, and $r>0$, the [phase theorem](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorLimit.lean) gives three cases.

| Error | Requirement for retaining the comparisons under all errors |
|---|---|
| $r<m$ | The geometric losses must be possible together. |
| $r>m$ | Survival arbitrarily close to the reference is impossible. |
| $r=m$ | On the same placement as all the losses, every active slot with $d_i(p)+r=t$ must decrease strictly. Every active slot with $d_i(p)-r=t$ must stay fixed or increase. |

At equality the product or component test applies to placements satisfying just those one-sided conditions. The distinction between strict and weak motion follows from the convention that an exact threshold hit is far.

### One radius distinguishes two models of hydroquinone

Use the [14-atom geometry](hydroquinone.md) with both hydroxyl hydrogens above the ring plane at the symmetric reference. This is an ideal test configuration. The graph has four permutations. Measure **all ordered squared distances**, allowing independent errors in Å², and compare each with $8.41$ Å², corresponding to 2.90 Å. Ask for arbitrarily close injective placements with trivial metric symmetry among the graph permutations and with all four permutations preserving the contact map for every allowed error.

| Restrictions on the geometry | Exact set of admissible error radii in Å² |
|---|---|
| All 14 bond lengths | $[0,0.3127]$ |
| All 14 bond lengths and all 20 incident bond angles | $[0,0.3127)$ |

The four limiting pairs, plus their reverses, each join a hydroxyl H to one of the two aromatic carbon neighbors of its attachment carbon. Their squared distances are $8.0973$ Å². The margin is $8.4100-8.0973=0.3127$ Å². To attain it all four squared distances must decrease strictly.

With the angles fixed, the sum at either hydroxyl end is identically $16.1946$ Å². Even one end therefore rules out the required simultaneous decrease. With lengths alone, in units of 0.01 Å move both hydroxyl hydrogens from absolute axial coordinate $311$ to $311-t$ and height $\sqrt{96^2-(32-t)^2}$ for small positive $t$. Each critical squared distance becomes $80973-418t$ in these squared units. A further small motion of one aromatic H breaks every nonidentity metric permutation without changing those four pairs.

Lean verifies [the exact inventory and conserved sum](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorMargin.lean), [the inward motion](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorQuinolSwing.lean), [the fixed-angle result](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorStiff.lean) and [the full interpretation, split_limit and distinguish](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorBoundary.lean). The radius is a property of these models and error conventions. It is not an experimental tolerance for hydroquinone.

## Designing cuts and deciding survival

Designing an instrument for a *fixed* table is a different experiment. For a specified desired group among finite candidates and a budget of cuts, [the finite design theorem](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorOrbitBudget.lean) reduces exact robust identification to a hitting problem. Use admissible cuts from the finite grid of readings minus the error radius. Each unwanted candidate needs a cut separating two readings on one of its cycles despite the errors. If a proper target is attainable at zero error, the [sharp radius](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorOrbitNoise.lean) is half the difference between two readings, with equality excluded even when one may redesign the cuts.

For example, the earlier planar hydroquinone comparison uses two H···H **lengths** and the common matching test. The midpoint cut is about 2.9126394 Å. It works below an error of about 0.6674067 Å. At the exact half-gap, even the raw pairs can all coincide, precluding any deterministic recoding of those pairs. See [the bounds](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorQuinol.lean) and [the optimality theorem](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorQuinolLaw.lean). The experiment above with all squared distances instead fixes the instrument and varies the allowed geometry.

For rational reference squared distances with a supplied realization, rational cuts, nonnegative rational error and a supported polynomial guard on the table, [executable_iff](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorQueryPlacement.lean) connects a Boolean decision procedure to the component test. It also checks feasibility and a nonidentity geometric symmetry at the reference. The general procedure uses real quantifier elimination. The [hydroquinone replay](../../../TetraStereo/Combinatorics/UniversalRingNetworkSensorQueryPrunedHydro.lean) at 0.30 Å² with lengths fixed uses a certified shortcut through four permutations, a terminal site and strict slack. The full elimination was not run for hydroquinone.

## Scope and verification

The criterion applies to every finite bond graph. It can return a negative answer, including for rigid structures. For arbitrary predicates the equivalence is mathematical. Effective computation requires suitable representations of the inputs. Existence arbitrarily close to a reference does not by itself produce a continuous path. The analytic arc theorem supplies such paths under its stated hypotheses. Neither a quantum or thermodynamic model nor a universal criterion of experimental accessibility is assumed.

The bounded Lean 4.28.0 check of the ring results used 33 entry points, 371 project modules and cached dependencies. The 43 observation modules contain 205 kernel-only assertions. The accompanying source package records the targets, module list, assertion counts and checksums. Verification concerns the stated models and proofs. Historical priority has not been assessed.
