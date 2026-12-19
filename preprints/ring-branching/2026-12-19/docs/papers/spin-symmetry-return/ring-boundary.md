# Where symmetry appears in ring measurements

Two questions about the same ring give different counts. How many distinct labellings of this shape give my reading? How many labellings of a nearby shape can come together at this one? At a symmetry gain the first count falls and the second rises.

[Main Lean theorem](../../../TetraStereo/Combinatorics/UniversalRingBoundaryLaw.lean) · [Measurement maps](../../../TetraStereo/Combinatorics/UniversalRingBoundaryDegree.lean) · [Cycle criterion](../../../TetraStereo/Combinatorics/UniversalRingBoundaryCycle.lean) · [Decision procedure](../../../TetraStereo/Combinatorics/UniversalRingBoundaryQuery.lean)

## The counting law

Take a finite set of sites $I$ with integer atom colors and directed bond colors, including the color for absence. Let $G$ be all permutations respecting those data. This permits fused, bridged, spiro and disconnected graphs. A placement $p$ in three dimensions gives the labelled table $D_{ij}=\|p_i-p_j\|^2$. Let $S$ be any admissible family of such tables. The abstract counting result even allows arbitrary numerical tables.

A faithful measurement $r$ has $r(D)=r(E)$ precisely when $E$ is obtained from $D$ by a permutation in $G$. Assume $r$ is continuous and closed on the entire numerical table space. Use the attainable range $M=r(S)$ with its relative topology and let $A=r^{-1}(M)$. This last operation admits every equivalent labelling of an accepted table. It leaves the attainable readings unchanged. If the constraints treat all allowed labellings alike, $A=S$.

For $D\in S$ and $y=r(D)$ define

* $H_D$ as the subgroup of $G$ preserving every table entry under simultaneous permutation of its two indices.
* $N(y)$ as the number of **distinct labelled tables** above $y$. Permutations giving the same table count once.
* $a(D)$ as the smallest stabilizer order recurring arbitrarily close to $D$ in $A$. Every sufficiently close table has order at least $a(D)$, and some table of that order occurs in every neighborhood. The center itself counts.
* $k(D)$ as the **local degree**. In a small neighborhood $B$ of $D$, take the largest number of distinct tables in $B\cap A$ giving any one common reading. The maximum is exactly $k(D)$ in every sufficiently small neighborhood. The maximizing reading may depend on $B$.

The [reconstruction theorem](../../../TetraStereo/Combinatorics/UniversalRingBoundaryLaw.lean) proves

$$
\boxed{\,N(y)\ k(D)\ a(D)=|G|,\qquad k(D)\ a(D)=|H_D|\,}.
$$

Let $R$ be the readings where $N$ is locally constant in $M$. Then

$$
\boxed{y\in\partial_M R\quad\Longleftrightarrow\quad k(D)>1.}
$$

The sensor in the theorem is explicit, finite and continuous. The same law holds for any continuous closed map on the ambient table space with precisely these fibers. The measured boundary uses one regular set for the whole range. There is no need to set an order threshold separately at each point.

For an open window in the full Cartesian placement space with at least three sites, the largest local count is exactly $|H_D|$, even **before** adding equivalent labels. Generic perturbations are asymmetric. An isometry at the center moves each relabelled perturbation back close to the original placement. This is why the open window itself need not be invariant. For $D$ isolated in $A$, all symmetries are locally forced and $k=1$, however large $|H_D|$ is. See [Peak](../../../TetraStereo/Combinatorics/UniversalRingBoundaryPeak.lean) and [LocalDegree](../../../TetraStereo/Combinatorics/UniversalRingBoundaryLocalDegree.lean).

## How the factors arise

Only finitely many permutations are involved. The equations for each permutation to preserve a table are closed. Consequently $H_E\subseteq H_D$ for every sufficiently close table $E$. Divide the relabellings of $E$ produced by $H_D$ into classes yielding the same labelled table. Each class has $|H_E|$ permutations. After choosing a sufficiently small neighborhood of $D$, exactly these copies are in it for every $E$ sufficiently close, where the required proximity depends on the neighborhood. The [local fiber theorem](../../../TetraStereo/Combinatorics/UniversalRingBoundaryFiber.lean) and [multiplicity calculation](../../../TetraStereo/Combinatorics/UniversalRingBoundaryMultiplicity.lean) give

$$
b_D(E)=\frac{|H_D|}{|H_E|},\qquad N(r(E))=N(r(D))\,b_D(E).
$$

Thus $N(r(D))$ divides the label count throughout a neighborhood in the realized output space. Maximizing $b_D(E)$ selects the smallest recurring order. This order need not describe a subgroup forced on every nearby table. The proof only uses the minimum of the orders. It makes no generic-subgroup assumption.

There is a stronger witness to emergence. One fixed, strictly smaller stabilizer occurs on open patches arbitrarily close to $D$. The proof allows disconnected feasible families. It supplies neither a continuous physical path nor an energy estimate. See [Regular](../../../TetraStereo/Combinatorics/UniversalRingBoundaryRegular.lean), [Labels](../../../TetraStereo/Combinatorics/UniversalRingBoundaryLabels.lean) and [Range](../../../TetraStereo/Combinatorics/UniversalRingBoundaryRange.lean).

For a question with distinguished labels kept fixed, use the original $S$. A gain there is equivalent to a specific permutation holding at $D$ and failing at arbitrarily close admissible tables. Equivalently, $D$ lies on the relative frontier of tables with strictly fewer symmetries. This version and the output version may differ if a constraint distinguishes sites the measurement interchanges. See [Metric](../../../TetraStereo/Combinatorics/UniversalRingBoundaryMetric.lean) and [Branch](../../../TetraStereo/Combinatorics/UniversalRingBoundaryBranch.lean).

## What survives without a group

For a measurement $f:X\to Y$, call $x$ a branch point when every neighborhood of $x$ contains distinct inputs with one common reading. Those readings can vary with the neighborhood. Let $n(y)=|f^{-1}(y)|$.

Suppose $X$ is Hausdorff, $f$ is continuous, open and closed, and its fibers have a finite uniform bound. Pick disjoint open neighborhoods $U_x$ of the inputs over $y$. Near $y$ every such neighborhood contributes at least one input, by openness. No other inputs appear, by closedness. Thus for sufficiently close $z$,

$$
n(z)=\sum_{x\in f^{-1}(y)}|U_x\cap f^{-1}(z)|.
$$

Each summand is positive. The count stays locally constant exactly when every input over $y$ has an injective neighborhood. Local maximum counts give an open dense set of locally constant values. The relative frontier of that set is exactly the set of readings with **some** branch point above them. Under a continuous open first measurement, branching of $g\circ f$ at $x$ is equivalent to branching of $f$ at $x$ or branching of $g$ at $f(x)$. See [Map](../../../TetraStereo/Combinatorics/UniversalRingBoundaryMap.lean), [Sum](../../../TetraStereo/Combinatorics/UniversalRingBoundarySum.lean) and [Degree](../../../TetraStereo/Combinatorics/UniversalRingBoundaryDegree.lean). The Lean function named **degree** there counts the distinct inputs of a particular value.

A counterexample joins two experiments by disjoint union. Measure $|t|$ on a real line and measure $t$ on a separate nonnegative half-line. Both report to the same half-line. There are two inputs at zero and three at every positive reading. Only the first origin branches. Two does not divide three. Lean verifies all the map hypotheses and this failure in [Asymmetric](../../../TetraStereo/Combinatorics/UniversalRingBoundaryAsymmetric.lean).

In the ring quotient, relabelling makes the local contributions equal. A branch at one representative corresponds to a symmetry gain at **every** representative. [Bridge](../../../TetraStereo/Combinatorics/UniversalRingBoundaryBridge.lean) obtains this through the general measurement theorem and the separate stabilizer calculation.

### Mathematical precedent

The neighborhood definition is classical. Peter Haïssinsky and Kevin M. Pilgrim define local degree by an infimum over neighborhoods of the maximum local fiber count immediately before Definition 2.1.1 in [*Coarse expanding conformal dynamics*, §2.1](https://arxiv.org/pdf/math/0612617#page=18). The [eventual maximum and its Lean comparison](../../../TetraStereo/Combinatorics/UniversalRingBoundaryIndex.lean) compute that quantity, since enlarging a neighborhood can only increase its maximum. Their finite branched coverings also impose global and local identities weighted by local degree and topological hypotheses. Our general measurement theorem counts distinct inputs directly. We have not assumed or proved that every constrained ring system is a finite branched covering in their sense. No historical priority is claimed.

## Why the ordinary distance boundary fails

Restrict the four squared ring edges to $(80,123)$ and both squared diagonals to $(123,250)$. Both examples below give embedded four-cycles. The entries in the middle column give consecutive squared edges, followed by squared diagonals.

| Placement | Report | Ambient position in six readings | Permutation symmetry |
|---|---|---|---|
| Puckered square | 104, 104, 104, 104, 200, 200 | Interior | Exchanges sites 1 and 3 |
| Irregular planar quadrilateral | 100, 81, 85, 122, 181, 202 | Frontier | Identity only |

In this open window the ordinary frontier detects coplanarity. If the protocol includes every pair distance on at least five sites in three dimensions, every attainable point is on the ambient frontier, even with additional channels. See [Counter](../../../TetraStereo/Combinatorics/UniversalRingBoundaryCounter.lean). A reflection fixing every site of a plane pointwise is invisible to site permutations. The spatial theorem concerns allowed **nonidentity site permutations** realized by Euclidean isometries of either orientation. Distances alone cannot distinguish handedness.

## From the tetrahedral cusp to a whole ring

The [tetrahedral calculation](positive-filters.md) gives the curved boundary $c^2=m^3$ over $0\le m\le 1$. The cutoff at $m=1$ contributes a separate edge. A harmonic of order $d>0$ gives a family of examples. For $z\in\mathbb C$, measure

$$
(m,c)=(|z|^2,\operatorname{Re}(z^d)).
$$

Its full two-dimensional range is $m\ge0,\ c^2\le m^d$. Equality holds precisely when one dihedral reversal fixes the amplitude. The two coordinates determine its orbit. These statements concern each harmonic's full range separately. [Harmonic](../../../TetraStereo/Combinatorics/UniversalRingBoundaryHarmonic.lean) and [HarmonicOrbit](../../../TetraStereo/Combinatorics/UniversalRingBoundaryHarmonicOrbit.lean) give the proofs.

There is a second obstacle when combining harmonics. A reversal of the ring has one index $j$ for every channel. A nonzero amplitude $z_i$ with character $\chi_i$ of order $d_i$ imposes $\chi_i^j\overline{z_i}=z_i$, hence one residue class modulo $d_i$ when solvable. Zero imposes no restriction. Two solvable classes can be checked together by choosing positive powers $a,b$ with $\chi_i^a=\chi_l^b$ of order $\gcd(d_i,d_l)$. Their compatibility is equivalent to reality of $z_i^a\overline{z_l^b}$, another boundary test of order one. Pairwise compatibility suffices by the generalized Chinese remainder theorem. This conclusion depends on the congruence structure. It does not apply to arbitrary local stereochemical constraints.

The [Fourier transformation](../../../TetraStereo/Combinatorics/UniversalRingBoundaryFourier.lean) packs two real channels as $(A+B)+i(A-B)$ so their exchange is conjugation. The [registration test](../../../TetraStereo/Combinatorics/UniversalRingBoundaryRegistration.lean) and [scan theorem](../../../TetraStereo/Combinatorics/UniversalRingBoundaryScan.lean) check all atom colors, directed bond colors and squared distances with one permutation. A cyclic action can move many rings at once. A [rotation](../../../TetraStereo/Combinatorics/UniversalRingBoundaryRotation.lean) requires the incompatible frequencies to vanish. For an unchorded cycle of any length at least three, rotations and reversals exhaust the graph possibilities, as [Cycle](../../../TetraStereo/Combinatorics/UniversalRingBoundaryCycle.lean) proves. For general ring systems the counting theorem uses the entire allowed permutation group.

A [verified noncoplanar four-cycle](../../../TetraStereo/Combinatorics/UniversalRingBoundaryHarmonicWitness.lean) has squared bond lengths $104,102,103,103$ and both squared diagonals $180$. At each frequency one reversal index works across every channel. **No index works across all frequencies.** The mixed tests detect the mismatch. This example separates a local success at every frequency from a whole-ring symmetry.

## Which measurements and which decisions?

The [polynomial probes](../../../TetraStereo/Combinatorics/UniversalRingBoundaryProbes.lean) list all $d=|I|^2$ entries of each relabelled table in a fixed order as coefficients of a polynomial $P_g(t)$. For $p=|G|$, sample $\prod_{g\in G}(s-P_g(t))$ on the integer grid from zero through $p$ and zero through $p(d-1)$, using truncated subtraction for an empty site set. A [size coordinate](../../../TetraStereo/Combinatorics/UniversalRingBoundaryOutput.lean) adds the maximum absolute entry, zero for the empty table. The resulting closed sensor separates the intended orbits. The large grid is an existence construction.

A different family of scalar readings works in an open placement window. For each allowed $g$, sum the squared changes of all squared distances, giving a nonnegative loss $L_g$. For each $j=1,\dots,p$, sum the products of $p+1-j$ distinct losses. This vanishes exactly when at least $j$ permutations survive. Small two-sided rescalings make every positive value interior in its individual scalar range. The number of separate scalar frontier hits is therefore $|H_D|$. See [Threshold](../../../TetraStereo/Combinatorics/UniversalRingBoundaryThreshold.lean) and [System](../../../TetraStereo/Combinatorics/UniversalRingBoundarySystem.lean). This scaling argument requires freedom of scale.

Two verified decision procedures use the repository's finite constraint language and real quantifier elimination. Both require a list covering all sites.

* [Decision](../../../TetraStereo/Combinatorics/UniversalRingBoundaryDecision.lean) tests a specified rational distance table or existence anywhere in the real **labelled** family.
* [Query](../../../TetraStereo/Combinatorics/UniversalRingBoundaryQuery.lean) tests the reading of a rational table or existence anywhere on the **unlabelled** frontier. It incorporates equivalent labellings at the center and in every approximation. It can decide this without expanding the sensor grid.

These are correctness results for exact real geometry. They do not estimate practical runtime, handle measurement noise, infer a Hamiltonian, predict chemical stability or decide IUPAC descriptors. Nothing here identifies this particular polynomial sensor with an experimental spectrometer.
