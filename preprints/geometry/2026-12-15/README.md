# What can a ring measurement settle?

**Eight studies in geometry and reconstruction · 15 December 2026**

Two rings can have every triangle in common even when only one has a mirror plane. Three distances can fit a model exactly while giving the wrong bond angle. Both examples lead to the same practical question. Which alternative structures survive the measurement, and which further test could rule them out?

[Lean assertions by name](ASSERTIONS.md) · [Machine-readable register](assertions.csv) · [Package checksums](../../../verification/records/geometry-supplement.sha256) · [Twenty numbered families](../../../CONTENTS.md)

| Question | Study and data | Lean entry checks |
|---|---|---:|
| [Can a ring reach its mirror without becoming achiral?](#orbits) | [Article](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/orbits/README.md) · [ZIP](../../../verification/packages/universal-orbits.zip) | [30](ASSERTIONS.md#orbits) |
| [Can three exact distances give the wrong chair?](#noise) | [Article](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/noise/README.md) · [ZIP](../../../verification/packages/universal-noise.zip) | [22](ASSERTIONS.md#noise) |
| [Can two rings share every triangle when only one is chiral?](#modes) | [Article](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/modes/README.md) · [ZIP](../../../verification/packages/universal-modes.zip) | [30](ASSERTIONS.md#modes) |
| [When can a bridge atom be left out of a calculation?](#hinges) | [Article](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/hinges/README.md) · [ZIP](../../../verification/packages/universal-hinges.zip) | [31](ASSERTIONS.md#hinges) |
| [What changes when the bridge atoms also need room?](#packing) | [Article](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/packing/README.md) · [ZIP](../../../verification/packages/universal-packing.zip) | [31](ASSERTIONS.md#packing) |
| [How much can the full E/Z table tell us about hidden signs?](#binary) | [Article](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/binary/README.md) · [ZIP](../../../verification/packages/universal-binary.zip) | [31](ASSERTIONS.md#binary) |
| [Can two forbidden hands determine a bond length?](#design) | [Article](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/design/README.md) · [ZIP](../../../verification/packages/universal-design.zip) | [20](ASSERTIONS.md#design) |
| [Can every rational test pass when a ring still fails to close?](#guard) | [Article](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/guard/README.md) · [ZIP](../../../verification/packages/universal-guard.zip) | [28](ASSERTIONS.md#guard) |

The studies use mathematical models with specified labels, angles, distances and permitted exchanges. Each section distinguishes the theorem from the geometric argument or computation applying it. The results leave chemical stability, experimental observability and universal IUPAC priority assignment open.

## Orbits

### Can a ring reach its mirror without becoming achiral?

Build a five-membered ring with unit edges and right angles at three specified sites. Keep every site individually labelled. A path connects each pose to its mirror and stays chiral throughout. Now allow the two arms to exchange by reversing the cycle. With that change alone, every route to the mirror must pass through one achiral shape, up to the permitted exchanges and proper rigid motions.

**What must an observer remember?** Even when one hand has been chosen, the number of distinguishable arm positions can be infinite. Let the last squared edge length vary in a band with rational endpoints 1 ≤ a < b < 2. In one continuous branch of the normalized model, each real position of the first arm has a different set of allowed completions. The indicator rows of these sets have continuum rank over any field. A coarse answer such as “same hand” cannot settle closure.

**Evidence.** Lean checks the five-site geometry and the rank transition. The endpoint convention matters. At *exact* unit closure, using only rational probes for the second arm gives countably infinite rank. With a positive-width band, dense rational probes retain continuum rank. The finite examples in `audit-16.json` and `audit-64.json` illustrate separation away from the boundary. The claims concern exact information and imply no activation energy.

[Read the study](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/orbits/README.md) · [Inspect 30 assertions](ASSERTIONS.md#orbits) · [Download the ZIP](../../../verification/packages/universal-orbits.zip) · Related families [006](../../../families/006/), [003](../../../families/003/), [011](../../../families/011/)

## Noise

### Can three exact distances give the wrong chair?

Assume a labelled six-cycle with equal bond lengths and equal internal angles θ above 60°. The length and angle are free. Every positive triple of opposite squared distances fits such a ring. If at least two readings differ, they fix all 15 pair distances. The sign of a consistently ordered volume on a longest opposite chord then distinguishes the two reflected placements.

**A calibration trap.** Squared readings of 44, 44 and 44 fit both a tetrahedral chair with squared edge length 12 and a planar regular hexagon with squared edge length 11. As unequal triples approach these numbers, their fitted parameters approach the planar values. Even an exact fit to the three chords leaves the ideal-ring assumption untested.

**Evidence.** Lean checks the inverse and its limiting behavior. If the common squared edge length lies in [ℓ,u] with 0 < ℓ ≤ u, and each squared reading has absolute error at most r ≥ 0, the sharp worst-case error for estimating 2 − 2 cos θ is min(1, (r + 2(u − ℓ))/u). The four force-field controls in `noise-heldout.json` compare the fitted model with 12 held-out distances. Independent scale information helped both chair seeds and increased the largest angle discrepancies for both twist seeds. These numerical controls give no experimental accuracy guarantee.

[Read the study](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/noise/README.md) · [Inspect 22 assertions](ASSERTIONS.md#noise) · [Download the ZIP](../../../verification/packages/universal-noise.zip) · Related families [016](../../../families/016/), [019](../../../families/019/)

## Modes

### Can two rings share every triangle when only one is chiral?

The ideal C₇₂H₁₄₄ rings labelled 107 and 151 have identical lists of all **23,220 distances** and all **1,656,360 unordered triangle shapes**, with multiplicities and hydrogens included. Ring 107 has a mirror plane. Ring 151 cannot be superposed on its mirror even when every atom label may be exchanged. The pooled lists lose which triangles share atoms.

**A four-atom test.** Join two sites whenever they lie closer than 27.67463 Å. Count paths of three edges through four different sites, counting a path and its reverse once. The rings give 770,848,978 and 770,848,982. In the complete family of 4,096 sign words, this one count separates all 122 shapes up to reflection. To distinguish the 192 classes under proper motions, add the sign of a volume sum. Distances alone give identical readings on a mirror pair.

**Evidence.** Lean proves the abstract histogram identities and the effect of reversing orientation on the signed sum. The geometric reduction uses the repeated cells in this family. Exact arithmetic in `mode-triangle.json`, `mode-paths.json` and `mode-handed.json` supplies the specific pair and classification. There are 118 distinct triangle histograms. Family 018 keeps carbon labels fixed, which explains its different count of 2,048 classes.

[Read the study](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/modes/README.md) · [Inspect 30 assertions](ASSERTIONS.md#modes) · [Download the ZIP](../../../verification/packages/universal-modes.zip) · Related families [008](../../../families/008/), [017](../../../families/017/), [018](../../../families/018/)

## Hinges

### When can a bridge atom be left out of a calculation?

Fix distinct junctions in three-dimensional space. Join any requested pair through its own private atom with two arms of length r > 0. The arm length may vary from bridge to bridge. If the endpoint distance d satisfies 0 < d < 2r and 1 − d²/(2r²) is an allowed bend cosine for each bridge, all bridges can be drawn together with distinct sites and no crossing of nonincident bonds. The free rotation about each pair of endpoints matters. Extra radii on private atoms change the question.

**Six junctions.** Join each member of one triple to every member of another through a unit-arm bridge. The nine bridges give 15 sites and 18 bonds. Require every pair of junctions to stay at least one unit apart. The smallest possible maximum absolute deviation of the nine bridge cosines from −1/3 is **(√178 − 13)/12 ≈ 0.028472**.

**Evidence.** Lean proves the real six-point extremum. If the nine cross squares lie in [R² − h²,R²] with R,h > 0, the largest achievable minimum squared separation is 2Rt − t² for t = min(h,R/2). The executable cage test uses rational tolerances. The note derives the irrational threshold from the real formula. The tiny-positive-tolerance example in `hinge-k33-1_100000000.json` requires distinct sites only. It imposes no unit junction clearance.

[Read the study](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/hinges/README.md) · [Inspect 31 assertions](ASSERTIONS.md#hinges) · [Download the ZIP](../../../verification/packages/universal-hinges.zip) · Related families [010](../../../families/010/), [011](../../../families/011/), [019](../../../families/019/)

## Packing

### What changes when the bridge atoms also need room?

Keep the same cage. Impose a distance of at least one on every nonbonded pair. The optimum for the nine bridge bends more than doubles. Worse, optimizing only the bridge angles forces a cosine error greater than 0.606 at a junction.

| Pairs requiring unit clearance | Bends scored against cosine −1/3 | Best possible maximum error |
|---|---|---:|
| The 15 pairs of junctions | 9 bridges | 0.028472… |
| All 87 nonbonded pairs | 9 bridges | 0.060286… |
| All 87 nonbonded pairs | All 27 bends | Between 0.15319008993 and 0.29826385222 |

**Evidence.** The second row has a written proof with interval checks. Lean checks the algebra for the specified contact pattern. The global argument forcing that pattern uses `packing-lower.log` and the placement certificate uses `packing-upper.log`. For the last row, Lean proves a necessary lower bound. A certified local solution gives the upper bound. **The global optimum for all 27 bends is open.**

**A separate theorem about forces.** Fix an injective drawing of a finite simple graph. Order its sites by height in any direction without ties. At each site consider the rays to earlier neighbors. Lean proves that these rays are independent for every such order exactly when, under every symmetric axial load, the sites with nonzero net force have the same convex hull as the endpoints carrying loads. Both hulls use site positions. This tests a supplied drawing and uses mathematical loads.

[Read the study](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/packing/README.md) · [Inspect 31 assertions](ASSERTIONS.md#packing) · [Download the ZIP](../../../verification/packages/universal-packing.zip) · Related families [010](../../../families/010/), [014](../../../families/014/), [011](../../../families/011/)

## Binary

### How much can the full E/Z table tell us about hidden signs?

Take a finite graph with positive scalar jumps on its edges. The E edges in a word form a set A. Each takes its given jump with either sign. Z edges have zero jump. Ask whether one height at each vertex realizes every jump at once. Write N(A) for the number of signings that do.

**One bit per word determines every count.** More generally, the integer vectors must form an additive subgroup with the property that membership of 2x implies membership of x. Split two signings into their half-sum and half-difference. They have complementary supports within A. This gives

```math
N(A)^2 = \sum_{B\subseteq A} N(B)N(A\setminus B).
```

Start from N(∅) = 1 and process larger supports in order. For each feasible nonempty A, the equation has just one positive solution. The [counting theorem](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/TetraStereo/Combinatorics/UniversalSupportCounts.lean#L183) is in a separate Lean module. The graph reconstruction algorithm is a written proof. In `check_ring_support_inverse.json` a different jump vector recovers the 16 feasible words and 1,440 lifts of family 002, counting two shoulder choices per Z. The same intact table can conceal different outcomes after an edge is removed.

**A separate spatial result.** A compiled formula selects one algebraic placement so all subsequent queries describe that same placement. A second theorem tests stability of reconstruction orders under independent site displacements. For nonnegative r in the ideal unit-bond tetrahedral case, suppose some center has four neighbors and all sites are more than 1/3 apart. Every angle stays strictly obtuse for all shifts of size at most r exactly when r < (3 − 2√2)/√3. The regular height orders from the packing study survive through r = 1/6 inclusive. The β-cyclodextrin example in `binary-cell.json` instead uses a supplied 77-heavy-atom crystal model. Its calculated displacement thresholds describe that input.

[Read the study](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/binary/README.md) · [Inspect 31 assertions](ASSERTIONS.md#binary) · [Download the ZIP](../../../verification/packages/universal-binary.zip) · Related families [002](../../../families/002/), [005](../../../families/005/), [011](../../../families/011/)

## Design

### Can two forbidden hands determine a bond length?

In a six-site network, B, C and A form a unit equilateral triangle. Each of X, Q and Y lies one unit from B and C. Set AX = 1, AQ = 5/3 and AY = r > 0. Require distinct sites, cos ∠XBY > 0 and cos ∠QBY > −40/81. Read the signs of X, Q and Y relative to the oriented anchor plane.

**Only one length works.** Exactly the words `+++` and `---` occur if and only if r = √(1/3). Three whole-word questions suffice and two can fail. If at least one word is feasible, the two exclusions `-++` and `+-+` already identify r. Excluding a word means proving that no pose realizes it. A missing observation in a sample gives no such guarantee.

**Evidence.** Lean checks the inverse, the question bounds and the common-design algorithm. Different words can use different poses at the same design. A separate scalar theorem gives a single forbidden triple (7/4, 5/4, (5 + √2)/4) in the closed cube [5/4, 7/4]³, with every rational triple allowed. The transfer to an eight-ring with a required Z uses auxiliary sites and exact angular constraints. The assembly and complexity reductions are written arguments. The saved candidate tests check particular scenes.

[Read the study](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/design/README.md) · [Inspect 20 assertions](ASSERTIONS.md#design) · [Download the ZIP](../../../verification/packages/universal-design.zip) · Related families [011](../../../families/011/), [019](../../../families/019/), [006](../../../families/006/)

## Guard

### Can every rational test pass when a ring still fails to close?

Yes. In a seven-site model with the bicyclo[3.1.1]heptane skeleton, join junctions X and Y by X–B–Y, X–C–Y and X–U–A–V–Y. Set all bonds except AV to unit length. The remaining length r = AV ranges from 47/50 to 24/25. Require the specified right angles at both junctions, cos ∠UAV = −1/20 and the strict window 0 < cos ∠XBY < 1/50. The only excluded length is **(√401 − 1)/20**. A four-membered ring would have to become square there. The ordered hands at the junctions can stay fixed. The strict angle condition causes the failure.

**Which tests suffice?** For m ≥ 2 prescribed yes-or-no questions and a given design domain, choose representative designs before seeing the partial table of desired answers. To decide if *every* design agrees, represent each value taken by each individual question. At most m designs suffice, and a family of eight-site cubes attains the bound. To decide if *some* design agrees, represent every simultaneous answer profile. Up to 2ᵐ may be needed for arbitrary Boolean profiles. This counts explicit representatives. It gives no bound on the cost of deriving them.

**The number base matters.** In the cube model the critical curve is r² + 2tr = 1, where t is the negative cosine of one bend. If both r and t must terminate in a prime-power base, there is no hit for 1/2 < r < 1. In bases with two distinct prime factors such pairs are dense on the curve for 0 < r < 1. Consider grids on which both coordinates have at most D digits after the decimal point.

| Length r | Tilt t | Smallest D giving a hit |
|---|---|---:|
| [0.99892, 0.99912] | [0.0009, 0.0011] | 340 |
| [0.999, 0.9999] | [0.0001, 0.001] | 1,494 |

**Evidence.** Lean proves the representative bounds, arithmetic grid thresholds and the spatial cube construction for sufficiently large indices. The seven-site derivation has a separate exact replay. The explicit bounds for the cube family from n = 3, or n = 73 with the extra angle, distance and segment conditions, use interval certificates. The grid examples concern exact inputs. They set no requirement on experimental decimal precision.

[Read the study](https://github.com/graviterra/stereolib/blob/f57b2fd082bc11f8f980dc4f891fac629e883245/docs/research-notes/geometry/guard/README.md) · [Inspect 28 assertions](ASSERTIONS.md#guard) · [Download the ZIP](../../../verification/packages/universal-guard.zip) · Related families [011](../../../families/011/), [015](../../../families/015/), [019](../../../families/019/)

## How to check a result

1. Choose a section and open its assertion register. The name opens the declaration at the pinned revision. The number in the next column opens the entry file at the corresponding check. Read the assumptions in the surrounding section.
2. From the collection root, verify the eight portable ZIPs with the command below. Extract each ZIP in its own directory. Its README gives the replay steps, requirements and scope. Verify the internal `SHA256SUMS` there before running a replay.
3. Compare the named files with the [CSV](assertions.csv). The archived build logs record focused checks with a dependency cache. Some logs carry dependency checkout warnings. File integrity, replaying a numerical example and compiling a Lean proof answer different questions. Follow the enclosed bounded build instructions for any compilation.

```sh
(cd verification/packages && sha256sum -c ../records/geometry-supplement.sha256)
```

The eight entry files contain 223 recorded assertion lines. The two additional binary modules covering support counts and sign switching have their own checks outside this count. The [earlier register](../../../formalizations/THEOREMS.md) retains its 146 selected declarations and the original family numbering.
