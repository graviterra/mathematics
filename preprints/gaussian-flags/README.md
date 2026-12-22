# What can two readings tell us about a third?

[**Scalar exchange, prediction and one additional observation**](../reconstruction/2026-12-22/) The three Gaussian papers in the 22 December collection follow the seven-reading construction. [Proof guide](../reconstruction/2026-12-22/research/gaussian-intrinsic/INDEX.md) · [Scope and remaining questions](../reconstruction/2026-12-22/research/gaussian-intrinsic/CHECKPOINT.md)

**Graviterra · Research with ChatGPT Astra · 16–20 December 2026**

[**One geometry for overlapping observations**](product-paths/) You observe a coin and a dial. I observe the same dial and a switch. Our readings must agree about which dial we share. Lean constructs a single geometry for equal-cell paths across all finite supports from one signed table and coding clock. [Disjoint paths add](product-paths/lean/TetraStereo/Combinatorics/ScopeGlobal.lean#L17) and [independence is exact](product-paths/lean/TetraStereo/Combinatorics/ScopeIndependent.lean#L40). [Scope and remaining assumptions](product-paths/#what-remains)

[**What survives four copies?**](replication/) Two observers forget different parts of the same experiment first. Give both observers the same four independent copies. For each observer, add the readings and divide by two. [Every matrix test](replication/lean/TetraStereo/Combinatorics/LossAlphabetReplication.lean#L27) in the formalized language keeps its rank, even for expressions mixing several blocks. Lean proves this for any positive copy count given the signed table. [The global replication theorem](product-paths/lean/TetraStereo/Combinatorics/ScopeReplication.lean#L30) compares the corresponding product paths.

[**A reading for every finite equal-cell path**](finite-paths/) How much changes if you remember a dial setting one unit longer? For three settings the squared distance is log₂ 3. For a coin it is 1. Given the signed table, Lean constructs readings on arbitrary finite nonempty alphabets, proves [coding independence](finite-paths/lean/TetraStereo/Combinatorics/LossGridIntrinsic.lean#L67) for fixed clock and placement, and verifies the metric and addition laws within a common refinement chain. Disjoint bit supports retain [exact rank products](finite-paths/lean/TetraStereo/Combinatorics/LossGridBlocks.lean#L51). The external input and the unequal-cell case remain open.

[**Different finite maps, one Gaussian reading**](bit-stability/) The two coin flips yield exactly the same limiting reading even though their finite maps always differ. Lean derives [a dimension-independent error bound](bit-stability/lean/TetraStereo/Combinatorics/StableReadings.lean#L14) from the signed table and proves [agreement on finite products](bit-stability/lean/TetraStereo/Combinatorics/StableReadings.lean#L30) for schedules with bounded original and translated energies. The external starting model remains open.

[**A six-way choice and two ways to flip it**](alphabet-routes/) A coin and a dial give six outcomes. After binary encoding, the local and global coin flips differ at every stage, yet their agreement tends to one. [Lean proves both statements together](alphabet-routes/lean/TetraStereo/Combinatorics/RadixSix.lean#L65). The construction also gives exact composition of changes of presentation for arbitrary finite alphabets. The path comparison above covers equal-cell paths on the encoded binary blocks.

[**A continuum of Gaussian readings from countably many bits**](rank-limits/) Give each finite prefix of an infinite binary string its own bit position. Each reading moves by √2 at every step, yet each pair of distinct streams eventually stabilizes at distance √2. From a table satisfying the signed tests, Lean constructs one complete metric image for all bounded sequences. [Any split into two colors](rank-limits/#what-survives-an-arbitrary-split) yields exact matrix independence between the metric closures generated on the two sides. [The selected limit](rank-limits/#the-general-theorem) · [Open steps](rank-limits/#what-remains-open) · [246-module package](rank-limits/reproduction.zip)

[**What survives when the coordinates change?**](uniform-paths/) Start with eight possible outcomes. Forget one bit at a time. In a table satisfying the signed tests, every numbering adapted to that path gives the same reading in the chosen reference frame. Lean constructs these readings on every finite binary cube with equal-size cells. [Every pair in the metric closure](uniform-paths/#what-happens-at-a-limit) has a centered Gaussian law. [Exact matrix independence](uniform-paths/#exact-independence-with-changing-supports) survives even when the two disjoint supports change at each step. [Remaining obligations](uniform-paths/#remaining-obligations) · [186-module replay](uniform-paths/reproduction.zip)

[**When two compound readings must be Gaussian**](harmonic-witnesses/) Compare A + B with A + C. The two readings share A. Lean proves that in every table satisfying the signed tests, **any pair of finite expressions** built from signed inputs, zero, nonnegative scaling and bracketed addition has a centered joint Gaussian law. Each pair has its own law. The theorem leaves open whether one joint law describes the whole family.

[**What supplies the table**](harmonic-witnesses/#what-supplies-the-table) A fixed score geometry now suffices to construct the harmonic witnesses and pass every finite test. Deriving that geometry from the external represented model and completing the extension to all paths remain open in Lean. [Where raw grids fail](harmonic-witnesses/#a-boundary-that-changes-the-answer) · [Path variance](harmonic-witnesses/#a-finite-formula-for-a-path) · [162-module package](harmonic-witnesses/reproduction.zip)

[**One table for every primitive signed pair**](signed-selection/) From approximate finite feasibility, Lean now derives a joint Gaussian law for every pair of signed bit readings, including those on overlapping bits. It constructs the independent copy for each proof. [What remains to prove about feasibility](signed-selection/#where-the-existence-proof-stands) · [87-module package](signed-selection/reproduction.zip)

[**When do finite rank tests force a Gaussian pair?**](rank-realization/) Given approximate finite feasibility and finite second moments, Lean constructs the shared rank table and the individual joint laws. A [separate growth criterion](rank-realization/#how-fast-may-the-number-of-copies-grow) shows exactly when harmonic replication has vanishing coefficient error. [Remaining geometric obligations](rank-realization/#what-remains-in-the-full-construction)

[**One gate and two median readings**](coherent-uniform/) We specify a coherent model by choosing ranks for two signed bit orbits. A three-bit flip tests the symmetry of both totals. [External existence](coherent-uniform/Consistency.md) supplies consistency. [Four Lean checks](coherent-uniform/#verification) cover parts of the written construction.

[**Median overlap is automatic**](automatic-median/) Every coherent equal-block model satisfying the restricted Gaussian path laws and exact disjoint matrix independence extends to arbitrary paths. [A selector and two controls](automatic-median/Proof.md) force the [median condition](threshold/Median.md). [Kernel checks](automatic-median/evidence/kernel.log)

[**What the small models miss**](threshold/) [392 partitions around one split](threshold/Arithmetic.md) · [Written extension proof](threshold/Extension.md) · [Lean checks](threshold/evidence/kernel.log)

[**Four bits force a loss of at least one sixth**](conditional-grid/FourBits.md) In a single-subspace representation, a question can depend on just three bits yet fail to fit inside their combined span. The seven possible error ranks have an [exact classification](conditional-grid/FourBits.md#exactly-which-seven-ranks-can-occur) for a fixed fourth bit.

[**Where the seven errors go**](conditional-grid/) The doubled group determines the best possible worst line error in the finite abelian setting. Two groups with the same size and minimum total error have [worst errors of two and eight bits](conditional-grid/Packing.md). [72-rank obstruction](conditional-grid/Obstruction.md) · [Lean checks](conditional-grid/evidence/kernel.log)

[**The best possible two-level error is ½ in the limit**](optimal-gap/) Four changes of questions [force the lower bound](optimal-gap/POLAR.md). Giving each reading [four rare chances to score high](optimal-gap/RARE.md) approaches it while keeping exact independence. The bias may vary. For unrestricted finite scores [Lean proves](optimal-gap/lean/TetraStereo/Combinatorics/TiltBound.lean#L113) the average squared change exceeds **0.0226214**. [How the proof works](optimal-gap/TILT.md) · [Reproduction archive](optimal-gap/reproduction.zip)

[**Why finite rational models cannot approach zero error**](arithmetic-depth/) The average squared error across the 84 elementary changes of three questions exceeds **3/140** at unit variance. [The proof](arithmetic-depth/GAP.md) uses the incidence pattern of seven lines. Lean [checks the bound](arithmetic-depth/lean/TetraStereo/Combinatorics/FanoGap.lean#L1393) from complementary bases and subspace data. The [rational frame theorem](optimal-gap/lean/TetraStereo/Combinatorics/ExactFrames.lean#L126) constructs the required data and derives the mean bound. [Reproduction archive](arithmetic-depth/reproduction.zip)

[**How much can a sum hide?**](four-frames/) The earlier conditional analysis asks what an atomless zero-error limit would require. The uniform obstruction now excludes that scenario for the exact signed finite rational model. The [finite bound](four-frames/SHIFT12.md) is inverse polynomial in the number of levels. [Four tests](four-frames/FOUR.md) show why changing weights inside full exterior models cannot beat 1/2.

[**Seven readings, 29 independent cycles, one equation**](one-octagon/) reduces the consistency test under the stated symmetries to one matrix identity. Our [four-direction example](four-directions/) preserves exact independence and has worst mean squared error **1/2**. A [cube argument](one-octagon/SQUARES.md) proves this is sharp for coordinate-invariant support rules. The exact infimum for the full signed model is unknown.

[**Can averaging erase the error?**](transport-gap/) Independent signed blocks with fair two-level scores and total variance one retain at least **1/60** mean squared error in one of six comparisons. [Lean proves a positive bound](transport-gap/lean/TetraStereo/Combinatorics/FlagCost.lean#L2457) whenever each block uses at most a fixed number of real score levels.

[**A finite test for exact independence**](rational-approximation/) reduces unbounded rational matrix tests to compatible projections and at most one rank check per nonzero chain entry per bin. The [four-dimensional witness](rational-approximation/lean/TetraStereo/Combinatorics/RationalWitness.lean) shows why sums and intersections alone can miss a dependence. See the [approximation bounds](rational-approximation/LIMITS.md) for individual tests.

[**Three coins give seven readings. Can they all fit?**](seven-closure/) The construction gives one rational limit with nested Gaussian laws and exact independence on separate linear blocks. Lean proves that every pair of model flags has a unique midpoint when tested against all filtrations of the distinguished lattice. [Metric midpoint](seven-closure/MIDPOINT.md) · [Continuous sums](seven-closure/FORMAL.md#what-determines-the-sum-of-two-continuous-flags) · [Proof outline](seven-closure/SEVEN.md) · [Kernel-checked results](seven-closure/FORMAL.md)

Take two fair bits. Read the first, the second, and whether they differ. Knowing any two readings tells you the third. What happens if you keep only information about pairs of the *spaces* attached to these readings?

In the example below, each reading has a Gaussian score. Raising the score threshold leaves a smaller subspace. The resulting nested family is called a **filtration** or **flag**. At a given threshold, take the dimension of the sum of the three subspaces and subtract the dimension they all share. Divide by the ambient dimension. Call this number the **spread**.

## Two systems agree on every pair and separate on triples

We can put two systems on the same space, with identical subspaces at the median and identical joint laws at every pair of thresholds. Both keep exact independence between constructions on the three readings and constructions on an outside bit. At the upper quartile their spreads differ.

| How the next threshold is built | Spread at the upper quartile |
|---|---:|
| Assign an independent magnitude to each reading | 139/256 |
| Refine by another binary digit | 511/1024 |
| Difference | **45/1024** |

[Proof and interpretation](absolute-independence/HISTORY.md) · [Finite replay](absolute-independence/verify_atom.py) · [Lean arithmetic](absolute-independence/lean/TetraStereo/Combinatorics/AbsoluteHistory.lean)

This example concerns the seven positive linear readings of three fair bits. Pair laws leave open how the next refinement is attached to the first. Both constructions fail an additional requirement that the three ways of adding two readings give the same flag.

## How the requirements fit together

1. **[An explicit construction on two bits](absolute-filtration/)** covers every partition of four outcomes. The [degree filtration](absolute-filtration/LEGACY.md) connects this question to the empty-simplex work. The [extension obstruction](absolute-filtration/GAP.md) explains why one cannot simply keep the same median geometry over the rationals on three bits.
2. **[Exact independence](absolute-independence/)** can be achieved for the seven positive readings using a [128-dimensional block](absolute-independence/HISTORY.md). A [separate construction](absolute-independence/SIGNED.md) allows signed chains of linear partitions and preserves exact independence, but gives the wrong covariance between a reading and the larger collection containing it.
3. **[Nested Gaussian covariance](nested-geometry/)** holds in an explicit construction after deleting any one point. [A finite obstruction](nested-geometry/LAYER.md) explains why all seven cannot coexist with independent frame scores and common sums in a nonconstant finite rational system. For Gaussian limits see [one scalar criterion](nested-geometry/CRITERION.md), [the exterior gap](nested-geometry/WEIGHTED.md) and [the transport obstruction](nested-geometry/TRANSPORT.md).
4. **[All seven in a rational limit](seven-closure/)** uses finite rings of increasing depth. A change of lift affects only a shrinking band of scores. The quotient permits division by each fixed nonzero integer. The [mean gap](arithmetic-depth/) separates this construction from finite rational stages with exact signed splittings.

The [operation theorem](absolute-independence/REDUCTION.md) explains why the covariance matters. Given the prescribed Gaussian laws for paths along a common chain, addition on disjoint supports holds exactly when every disjoint pair has zero covariance. Full independence implies that last condition. These results concern explicit restricted constructions. They do not supply an unrestricted arithmetic object.

## Sources and verification

We use the terminology of Ulam.ai, [*Shtukas over Spec Z*, §§4–5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11) and the [released Gaussian geometry framework](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModelRealization/GaussianModels/GaussianGeometry.lean#L23-L41). The notes identify written arguments, formal statements with hypotheses and finite computations separately. No historical priority claim is made.

| Package | Sources and scope | Recorded Lean replay |
|---|---|---|
| [One geometry for overlapping observations](product-paths/reproduction.zip) | [Scope and replay](product-paths/#verification) | [44 additional modules](product-paths/evidence/kernel.log) |
| [What survives four copies?](replication/reproduction.zip) | [Scope and replay](replication/#verification) | [27 additional modules](replication/evidence/kernel.log) |
| [Equal groups on every finite alphabet](finite-paths/reproduction.zip) | [Scope and replay](finite-paths/#verification) | [35 additional modules](finite-paths/evidence/kernel.log) |
| [Different maps, one Gaussian reading](bit-stability/reproduction.zip) | [Scope and replay](bit-stability/#verification) | [55 additional modules](bit-stability/evidence/kernel.log) |
| [Two ways to flip a six-way choice](alphabet-routes/reproduction.zip) | [Scope and replay](alphabet-routes/#verification) | [11 additional modules](alphabet-routes/evidence/kernel.log) |
| [A continuum of Gaussian readings](rank-limits/reproduction.zip) | [Scope and replay](rank-limits/#verification) | [60 additional modules](rank-limits/evidence/kernel.log) |
| [Equal-cell paths and Gaussian limits](uniform-paths/reproduction.zip) | [Scope and replay](uniform-paths/#verification) | [24 additional modules](uniform-paths/evidence/kernel.log) |
| [Gaussian pairs with shared inputs](harmonic-witnesses/reproduction.zip) | [Scope and replay](harmonic-witnesses/#verification) | [75 additional modules](harmonic-witnesses/evidence/kernel.log) |
| [All primitive signed pairs](signed-selection/reproduction.zip) | [Scope and replay](signed-selection/#replay) | [13 additional modules](signed-selection/evidence/kernel.log) |
| [Finite tests for Gaussian pairs](rank-realization/reproduction.zip) | [Scope and replay](rank-realization/#replay) | [74 modules](rank-realization/evidence/kernel.log) |
| [One gate and two median readings](coherent-uniform/reproduction.zip) | [Proof map](coherent-uniform/#verification) | [Kernel replay](coherent-uniform/evidence/kernel.log) |
| [Information and four comparisons](four-frames/reproduction.zip) | [Six-module proof map](four-frames/#what-lean-checked) | [Kernel replay](four-frames/fresh-replay.log) |
| [Two bits and extension tests](absolute-filtration/reproduction.zip) | [Proof map](absolute-filtration/#proof-map) | [Three modules](absolute-filtration/fresh-replay.log) |
| [Independence and addition](absolute-independence/reproduction.zip) | [Verification scope](absolute-independence/#what-was-checked) | [Three modules](absolute-independence/fresh-replay.log) |
| [Six readings and the seventh](nested-geometry/reproduction.zip) | [Verification scope](nested-geometry/#verification) | [One module](nested-geometry/fresh-replay.log) |
| [Six signed comparisons](transport-gap/reproduction.zip) | [Frame hypotheses and bounds](transport-gap/PROOF.md) | [Kernel replay](transport-gap/fresh-replay.log) |
| [Finite rational independence](rational-approximation/reproduction.zip) | [Proof](rational-approximation/INDEPENDENCE.md) | [Kernel replay](rational-approximation/fresh-replay.log) |
| [Seven Gaussian readings](seven-closure/reproduction.zip) | [Proof map](seven-closure/FORMAL.md) | [Kernel replay](seven-closure/fresh-replay.log) |

[Archive checksums](../../verification/records/gaussian-flags.sha256) · [How to cite this research](../../CITATION.md#gaussian-filtrations)

Extract each ZIP into a separate directory. Follow the instructions in that directory's README. The recorded replays use Lean 4.28.0 with one module per build. Check the build plans before running any Lean checks.
