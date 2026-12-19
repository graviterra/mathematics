# Two shapes can reveal a symmetry that all separate readings miss

**Michael J Reale, Ph.D.** (Graviterra) and **ChatGPT Astra**

[General criterion](../../../TetraStereo/Combinatorics/UniversalRingNetworkCriterion.lean) · [Arbitrary placement windows](../../../TetraStereo/Combinatorics/UniversalRingNetworkPlacement.lean) · [Sharp example](../../../TetraStereo/Combinatorics/UniversalRingNetworkEightSharp.lean) · [Exact distance to closure](../../../TetraStereo/Combinatorics/UniversalRingNetworkEightNearest.lean)

A ring system shares its sites across all the rings that contain them. A distance table is admissible only when **one placement realizes every entry and every fixed bond at once**. There is a second, independent choice about observations. When several pairs of tables are compared, must the same atom correspondence explain all of them?

In a crossing-free eight-site framework with eighteen fixed bars, the answer changes what can be learned. Two different hidden symmetry groups agree on every separate comparison. Even all the copies of one shape, together with the centre, can fail under joint comparison. Two different shapes with a common correspondence recover the entire hidden group. Both can be chosen arbitrarily close to the centre.

## An exact criterion for any finite graph

Let $p$ place distinct labelled sites in three-dimensional Euclidean space, with squared-distance table $D$. The uncoloured bond support and $D$ are known. Let $K$ consist of the permutations preserving both. A marking assigns colours to sites and ordered bonds, reserving zero for absent bonds. The target $H$ consists of the elements of $K$ that also preserve these colours. Reflections are included. The observations never return $H$ or a list of its elements.

Work in a window $X$ of achievable complete tables around $D$. Each bonded entry stays fixed. For the following criterion the window contains $D$, is closed under $K$, and lies in the central cell. In that cell each entry is closer to its original value than to any other distinct value in $D$. A match between tables in the cell must preserve $D$. Intersecting the cell and the fixed-length family with any positive-radius ball about $D$ gives such a window.

For a shape $E$ write $S_E$ for the permutations preserving its whole table, and put

$$
N=K\cap\bigcap_{E\in X} S_E .
$$

**Shared correspondence.** For each $a\in K$, ask whether one allowed permutation simultaneously realizes the comparisons $D\mapsto D$ and $E\mapsto E^a$ for the chosen shapes. Here $E^a_{ij}=E_{a(i),a(j)}$. The set of positive addresses is exactly $NH$. A finite choice of shapes made before the marking suffices. Consequently, **all admissible markings are identifiable up to their central symmetry groups if and only if $N=\{1\}$**. For an individual marking the returned set equals $H$ whenever $N\le H$.

The converse is about actual site and bond colours. If $N$ moves a site, colour its $N$-orbit alike and give the complement a second colour. Give every present bond the same label. Now change just that site's colour to a third colour. The group shrinks. Any old match can still be made to fix that site by composing with an invisible element of $N$. The two markings agree even on arbitrarily large joint records. See [the one-site refinement](../../../TetraStereo/Combinatorics/UniversalRingNetworkRefine.lean) and [the common tests](../../../TetraStereo/Combinatorics/UniversalRingNetworkJoint.lean).

Each newly chosen shape can remove at least half the remaining candidates until only $N$ survives. The number $b$ of reference shapes beyond the anchor satisfies $2^b|N|\le |K|$. This [bound](../../../TetraStereo/Combinatorics/UniversalRingNetworkQueryBudget.lean) counts shapes. Testing addresses can require many comparisons and relabelled copies.

**Separate readings.** The ordinary channel reports equality exactly when some marking-preserving permutation matches the two input tables. A different permutation can witness each equality. For $a\in K$ the equality bit at $E$ is

$$
R_H(S_E,a)=[\,\exists h\in H:\; ah^{-1}\in S_E\,].
$$

Two markings give the same entire equality partition on $X$ exactly when these bits agree at every attainable mask and address. In particular an intersection of single-shape stabilizers alone does not decide ordinary recovery. The [finite panel theorem](../../../TetraStereo/Combinatorics/UniversalRingNetworkPanel.lean) and [transfer proof](../../../TetraStereo/Combinatorics/UniversalRingNetworkOrdinary.lean) show that one pose per inclusion-minimal attainable mask suffices. When several groups fit the data, the [decoder](../../../TetraStereo/Combinatorics/UniversalRingNetworkDecide.lean) returns the exact ambiguity set.

**Small windows.** There are finitely many masks, even if the realization space contains infinitely many shapes or meets itself at a singular point. The masks seen arbitrarily close to $D$ are exactly those present in every sufficiently small table ball. Registration by a Euclidean isometry puts every sufficiently close table inside a prescribed placement neighbourhood. Hence the two local decisions hold for every sufficiently small ambient placement neighbourhood, including ones that are asymmetric. The neighbourhood must contain an open set around the centre before applying the bond constraints. Access to only one selected branch is a different experiment.

## Fused and bridged examples

* For two heads joined by $n\ge3$ two-edge paths, allow or omit a direct head bond. Assume distinct sites and every intermediate site off the head axis. If all intermediate sites are equidistant from the two heads, exchanging the heads is invisible under every locked deformation. If even one pair of incident lengths differs, one sufficiently chosen nearby shape and its copies recover the group by ordinary comparisons. The [dichotomy](../../../TetraStereo/Combinatorics/UniversalRingNetworkObstructionExact.lean) and [concrete three-path test](../../../TetraStereo/Combinatorics/UniversalRingNetworkObstructionReplay.lean) apply to both choices of the head bond.
* Two triangles sharing an edge give $K_4$ minus one edge. Every central candidate remains invisible. The sole nonbond is already preserved as an unordered pair.
* [Hinged fragments](../../../TetraStereo/Combinatorics/UniversalRingNetworkHinge.lean) may contain arbitrary internal connectivity. A sufficient condition is that each nonidentity candidate takes some off-axis pair straddling a two-site hinge to a pair on one side. Successive exact turns retain the distinctions already made. The [one-shape theorem](../../../TetraStereo/Combinatorics/UniversalRingNetworkResult.lean) provides the required copies in any open placement window.
* If any two distinct unordered nonbonds have distinguishable distance functions over the family, the remaining obstruction is purely combinatorial. A persistent candidate must preserve each nonbond individually. Only vertices with no nonbond neighbours and isolated pairs in the complement graph can move, subject to membership in $K$. See [the complement criterion](../../../TetraStereo/Combinatorics/UniversalRingNetworkQueryKernel.lean).

## The eight-site separation

The exact coordinates use arbitrary length units.

| Site | Coordinates | Site | Coordinates |
| --- | --- | --- | --- |
| $a$ | $(1,0,0)$ | $b$ | $(-1,0,0)$ |
| $c$ | $(0,2,3)$ | $d$ | $(0,-2,3)$ |
| $u$ | $(0,0,0)$ | $v$ | $(0,0,3)$ |
| $r$ | $(0,0,-1)$ | $s$ | $(0,0,-2)$ |

Lock $ac,ad,bc,bd,uc,ud,va,vb,uv,rs$ and all eight bonds from $\{r,s\}$ to $\{a,b,c,d\}$. The tetrahedron $r,s,a,c$ registers the frame. The lengths and injectivity then force $b,d$. The two axial anchors avoid placing a site inside another bar, a defect of the simpler six-site model with bars $ab$ and $cd$. The [embeddedness proof](../../../TetraStereo/Combinatorics/UniversalRingNetworkEightEmbedBall.lean) treats entire closed segments and every realization of each sufficiently nearby table.

Write $A=(a\,b)$ and $B=(c\,d)$. The [central candidates](../../../TetraStereo/Combinatorics/UniversalRingNetworkEightGroup.lean) are $1,A,B,AB$. With all bonds alike this is also the hidden group. Marking $ac$ and $bd$ specially in both directions leaves $\{1,AB\}$.

| Motion | Surviving candidates | How the smaller group can match address $A$ |
| --- | --- | --- |
| $u$ swings, $v$ stays | $1,B$ | Use $AB$ |
| $v$ swings, $u$ stays | $1,A$ | Use $1$ |
| Both comparisons together | $1$ in the intersection | No single match |

The rows for swings refer to the [chosen symmetry-breaking probes](../../../TetraStereo/Combinatorics/UniversalRingNetworkEightMove.lean). At every locked placement at least one of $A,B$ survives. This explains [agreement on every ordinary reading](../../../TetraStereo/Combinatorics/UniversalRingNetworkEightHidden.lean). Every candidate commutes with both swaps, so relabelling one shape as often as desired cannot remove the surviving swap. Two different shapes suffice with one two-pair yes/no question per candidate. The group is recovered for every marking by this procedure.

## Why the closure obstruction first appears at fourth order

For this section only release $uv$, keeping the other seventeen lengths exact. Write $E_{ij}$ for a squared distance. Define
$$
x=E_{ua}+E_{ub}-2,\qquad y=E_{vc}+E_{vd}-8,\qquad e=E_{uv}-9 .
$$

After registering the six frame sites, $x,y$ are twice the squared displacements of $u,v$. All injective placements with those seventeen locks satisfy the [measurement identity](../../../TetraStereo/Combinatorics/UniversalRingNetworkEightResidual.lean)
$$
x,y\ge0,\qquad xy=72e.
$$
Restoring the last bond forces $x=0$ or $y=0$. The branch choice follows from a product visible in the distance measurements themselves.

Let $d$ be the smallest possible maximum Euclidean site displacement to any injective exact realization of all eighteen lengths. Let $d_0$ denote the same optimum with all six frame positions held fixed. Then
$$
2d_0^2=8d^2=\min(x,y),\qquad d^4\le \tfrac98 e.
$$
Returning the less displaced site to its midpoint solves the [fixed-frame problem](../../../TetraStereo/Combinatorics/UniversalRingNetworkEightResidualRepair.lean). Translating the corrected realization halfway back attains half that displacement. The [matching lower bound](../../../TetraStereo/Combinatorics/UniversalRingNetworkEightLower.lean) follows because an exact target must satisfy one of the midpoint conditions. The vector $2u-a-b$ or $2v-c-d$ must vanish there, and each such vector can change by at most four times the largest site displacement. The optimal correction can be chosen embedded near the centre.

The [trial path](../../../TetraStereo/Combinatorics/UniversalRingNetworkEightTrial.lean) holds the frame fixed and takes
$$
u(t)=\frac{(6t,0,6t^2)}{1+t^2},\qquad
v(t)=\frac{(0,6t,3-3t^2)}{1+t^2}.
$$
Both velocities at zero are nonzero. All seventeen locks hold identically, $x=y=72t^2/(1+t^2)$ and
$$
e(t)=\frac{72t^4}{(1+t^2)^2}.
$$
Thus a simultaneous trial can agree through cubic order while failing exact closure. The [sharp nearest-repair theorem](../../../TetraStereo/Combinatorics/UniversalRingNetworkEightNearest.lean) attains the constant $9/8$ at arbitrarily small nonzero parameters.

## What has been checked

The [real feasibility formula](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuery.lean) enforces all locks and the mask on the same table and uses one injective realization. [Rational squared distances](../../../TetraStereo/Combinatorics/UniversalRingNetworkQuerySpectrum.lean) give executable decisions over real placements. The [subgroup search](../../../TetraStereo/Combinatorics/UniversalRingNetworkFast.lean) uses orbits on sites and ordered present edges to test which subgroups can actually arise. It still enumerates permutations and subsets of $K$. Quantifier elimination and nonbond partitions can be expensive. The decoder needs equality data for the probes. The geometric existence proofs do not implement a laboratory protocol or a fast sampler.

On the auxiliary six-site framework an executable check finds five possible central groups. Lean [proves the three masks](../../../TetraStereo/Combinatorics/UniversalRingNetworkFastSpectrum.lean) and [the exact two remaining groups](../../../TetraStereo/Combinatorics/UniversalRingNetworkFastResult.lean) for plain ordinary readings. These are structural proofs of the output. No full-scale quantifier-elimination benchmark is claimed.

This is a model of sites, distances and exact comparison data. Six of the eight sites have degree five. The example establishes a straight-bar embedding, without claims about allowable chemical valences, energy, steric radii, experimental accessibility, chirality-sensitive measurements or a particular molecule. Historical priority has not been assessed here.
