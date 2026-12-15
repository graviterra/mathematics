# What can we infer from a molecular record?

A record can leave several structures possible. Ask which ones survive every observation together. That question exposes errors in format conversion, suggests which distance to measure next and reveals when a local check can miss a contradiction.

| Question | Result |
|---|---|
| [How do you test a conversion when some stereochemistry is unknown?](#01-records) | Two incompatible records become the same string |
| [When is checking each ring separately enough?](#02-closure) | Every pair closes. The three bridges cannot. |
| [Why can a smaller local check become conclusive?](#03-hands) | Shared orientation reduces the test from eight sites to five |
| [Which extra distances will determine the whole table?](#04-anchors) | Count the unresolved groups to choose the next distance |
| [What information is discarded when a program reports a single match?](#05-ties) | How many assignments tie for best? |
| [How much geometry can a pooled description lose?](#06-quartets) | A fourth carbon reveals what every triangle missed |

## 01 records

### Two incompatible records become the same string

A conversion test passed all 40 fully specified configurations of a model cage. When the test included partially specified records, 36 of the 621 observations came back allowing twice as many configurations.

Two Standard InChI records for C₄₆H₇₆ differ by one sign. Each permits 20 graph configurations. None is common to both. In the tested workflow they produced the same canonical isomeric SMILES.

**After import, SMILES export and readback**

| Observation | Result |
|---|---:|
| Same identifier | 504 |
| Changed identifier, same possibilities | 81 |
| Twice as many possibilities | 36 |

**Mathematical result.** Represent a partial observation by the set of complete assignments consistent with it, identifying allowed exchanges of the bridgeheads. The two disjoint sets of 20 prove that a decoder given only the merged string cannot recover both inputs.

**Consequence for chemistry.** Include partially specified structures in regression tests. Keep the original identifier and compare the sets of allowed configurations before and after conversion. A changed string alone would flag 81 extra cases. With the full Standard InChI retained, the recovery procedure restored all 621 identifiers in this test.

**What was checked.** Lean checks the graph partition. The conversion counts come from RDKit 2025.09.6 with InChI 1.07.3 and newer stereo perception. Physical realizability of all 40 graph classes is open.

[Study 007](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/007/README.md) · [Lean · partial_observations_partition_cage](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/AlkeneNetworkSwitching.lean#L153) · [Conversion replay](https://github.com/graviterra/stereolib/blob/e26dacd78c63db9d5d91294f733585c41bdde597/validation/ring-chronology/check_partial_cage_exchange.py) · [Compare the records](https://www.graviterra.org/stereolib-compare)

## 02 closure

### Every pair closes. The three bridges cannot.

Three bridges join the same two benzene caps in a fixed projection. With all eight double bonds set to E, every pair of bridges can close, but each pair requires a different separation between the caps.

The caps can have only one depth separation in a single drawing. Of the 256 possible E/Z words, separate cycle checks accept 17. Only 16 admit a common assignment. Every one of the 16 has Z at site eight.

**Required depth separation in the all-E drawing**

| Observation | Result |
|---|---:|
| Bridges A and B | 0.00 Å |
| Bridges A and C | 5.12 Å |
| Bridges B and C | 5.20 Å |

**Mathematical result.** For finite simple graphs with absolute height differences in {0,…,m}, when does separate cycle feasibility imply a global assignment for every labelling? At m = 1 all graphs qualify. At m = 2 exactly the graphs without a K₄ minor qualify. At m ≥ 3 exactly the cyclically orientable graphs qualify. In a cyclically orientable graph, the edges can be directed so that each chordless cycle runs consistently in one direction.

**Consequence for chemistry.** When two rings share atoms, carry their coordinates from one test to the next. Otherwise the same atom can silently occupy different positions in different parts of the calculation.

**What was checked.** The graph classification is a written theorem. Lean checks all 256 words given the signed steps. The reduction from the synthetic C₆₈H₁₀₂ projection is separate. The model omits energy and steric screening.

[Study 002](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/002/README.md) · [Lean · word_law](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/formalizations/lean/TetraStereo/Combinatorics/UniversalWordLaw.lean#L64) · [Classification · Theorem 4](https://github.com/graviterra/stereolib/blob/e26dacd78c63db9d5d91294f733585c41bdde597/docs/research-notes/overlap-note.pdf) · [Try the three bridges](https://www.graviterra.org/stereolib#sl-bridges)

## 03 hands

### Shared orientation reduces the test from eight sites to five

Two disjoint tetrahedra can each satisfy a handedness request on their own. If one check silently reflects its coordinates, the two requests may disagree in the common structure.

A tetrahedron with one vertex replaced shares three vertices with the original. Five labels suffice to compare both frames at once. A chain of these comparisons can carry one choice of handedness across a structure.

**Sharp worst-case size of a local test**

| Observation | Result |
|---|---:|
| Reflection-invariant tests | 6 labels |
| Handedness requests checked locally | 8 labels |
| One shared orientation assignment | 5 labels |

**Mathematical result.** Take distinct labelled sites in three dimensions with a complete squared-distance table. The five-label criterion requires a single assignment, shared by every check, of whether each ordered quadruple has positive signed volume. It is an existence criterion. Finding a consistent assignment is a separate task.

**Consequence for chemistry.** For exact coordinate validation, preserve a common choice of orientation across fragments. The intermediate reference tetrahedra can be geometric objects even when they have no stereochemical name.

**What was checked.** Lean proves the three bounds and examples showing each is sharp for its stated tests. With missing distances, local tests must also share one completion.

[Study 015](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/015/README.md) · [Lean · five_iff](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalAtlasFive.lean#L43) · [All three bounds](https://github.com/graviterra/stereolib/blob/e26dacd78c63db9d5d91294f733585c41bdde597/TetraStereo/Combinatorics/UniversalAtlasResults.lean)

## 04 anchors

### Count the unresolved groups to choose the next distance

Suppose three noncollinear anchors have known distances to every site. Each remaining site has a known projection onto their plane and a known absolute height. What remains is the choice of side.

Group off-plane sites with the same projection and absolute height. Connect profiles whose relative sides are fixed by additional pair readings. With three connected components, measuring from one component to the other two settles the distance table.

**Example with three unresolved components**

| Observation | Result |
|---|---:|
| Placements up to translation and proper rotation | 8 |
| Distinct distance tables | 4 |
| Further exact pair readings needed | 2 |

**Mathematical result.** With c connected components, the 2ᶜ possible placements give 2ᵐ distinct tables, where m = max(c − 1, 0). Each new pair can merge at most two components. A spanning tree attains the bound of m extra readings. Adaptive choices cannot improve it.

**Consequence for chemistry.** Choose pairs that connect different unresolved components. Measuring within a component repeats information already fixed. A complete distance table still cannot tell a structure from its overall mirror.

**What was checked.** Assume an existing placement of distinct labelled sites in three dimensions. The Lean result uses rational anchor data. Distances to three different neighbours at each site do not supply the three common anchor rows.

[Study 016](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/016/README.md) · [Lean · fixed_optimal](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalPlaneAdaptive.lean#L80) · [Adaptive lower bound](https://github.com/graviterra/stereolib/blob/e26dacd78c63db9d5d91294f733585c41bdde597/TetraStereo/Combinatorics/UniversalPlaneAdaptive.lean#L62)

## 05 ties

### How many assignments tie for best?

Consider 2,048 classes of an ideal C₇₂H₁₄₄ ring. Every pair of distinct classes has the same best error. Yet the number of hydrogen assignments attaining it takes 97 different values.

Keep carbon labels fixed. At each carbon, keep or swap its two hydrogen labels consistently. For atom pairs at most eight bonds apart, minimize the largest absolute discrepancy in squared distances. Count every assignment attaining that minimum. The two examples below flip the same site in a pattern of twelve carbon heights.

**Optimal assignments after one change**

| Observation | Result |
|---|---:|
| Flip one site from a uniform pattern | 512,000,000,000 |
| Flip the same site from an alternating pattern | 385,271,988,224 |

**Mathematical result.** For these 2,048 classes, exact multiplicities from five fixed reference comparisons suffice in the worst case. Four suffice when a later reference may depend on earlier answers. Both minima come from finite searches.

**Consequence for chemistry.** When a fit is ambiguous, retain the multiplicity and the error definition. Using ordinary distances instead of squared distances gives 4,096 optimal assignments for every distinct pair in this model. That change erases the signal.

**What was checked.** The separate Lean result proves eleven-query recovery assuming a transfer formula. The sharp four- and five-query results are computational. Experimental access to exact multiplicity remains open.

[Study 018](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/018/README.md) · [Lean · eleven_iff](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalGaugeProbe.lean#L162) · [Model and search](https://github.com/graviterra/stereolib/blob/e26dacd78c63db9d5d91294f733585c41bdde597/docs/research-notes/geometry/gauge/README.md) · [Decode a ring](https://www.graviterra.org/stereolib#sl-counts)

## 06 quartets

### A fourth carbon reveals what every triangle missed

Two model rings have identical indexed R/S assignments and identical inventories of element-labelled triangles, including hydrogen. A particular four-carbon shape occurs three times in one model and twice in the other.

Each triangle retains three distances. Pooling the triangles discards which corners they share. A four-site test keeps six distances tied to the same four corners. Here the difference survives rounding each carbon distance to the nearest picometre.

**One four-carbon shape after rounding**

| Observation | Result |
|---|---:|
| First model in the paper | 3 matches |
| Second model in the paper | 2 matches |

**Mathematical result.** The analogous pitch problem counts translated patterns around a circle. In the 24-step family of 172 rotation classes with one note per opposite pair and known pair counts, four fixed clockwise quartet tests or two adaptive tests recover a pattern up to rotation.

**Consequence for chemistry.** Use the pair to test any molecular descriptor built only from these pooled triangles and R/S assignments. It must give both models the same value. Retaining common atom indices changes the problem.

**What was checked.** The molecular construction and the musical census have different proofs and different stencils. The pitch pair has a published precedent in Jan Simon’s thesis, Example 3.15. The rounded test is a finite calculation on exact model coordinates.

[Study 008](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/008/README.md) · [Four-carbon verifier](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/verification/rounded_shape.py) · [Musical census](https://github.com/graviterra/mathematics/blob/014e2736f35623e593413c56b99dfb3319a1264f/families/008/MUSIC-MATH.md) · [Try the musical test](https://www.graviterra.org/discoveries#gt-music)

## Reading the evidence

A proof in Lean checks a precise mathematical statement. A software replay tests a particular implementation. A structural model describes the geometry its assumptions allow. None by itself establishes historical priority or a universal chemical naming rule.

[Theorem index](formalizations/THEOREMS.md) · [How to reproduce the calculations](verification/) · [How to cite the collection](CITATION.md)
