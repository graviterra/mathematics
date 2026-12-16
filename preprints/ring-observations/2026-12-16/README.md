# What a ring measurement preserves

**15 research packages · 16 December 2026**

[Named statements](../../../formalizations/THEOREMS.md) · [Archive checksums](../../../verification/records/ring-observations.sha256) · [Citation and attribution](../../../CITATION.md)

## Where to start

**How much does anonymity cost?** On [210 sites](../../ring-witnesses/2026-12-16/), three fixed totals recover the original prime period through 29 flips, matching the full word. On [1,470 sites](four-counts/), two damaged words agree at every tick after 204 flips each. Keeping all site labels still guarantees recovery through 209 flips. A four-site reading distinguishes this particular pair.

**Can one mechanism represent every set of rates?** A [chain of hinged rings](moving-rates/) realizes the possible joint rates of a finite polynomial system. The chain depends only on the number of readings. Two additional measurements encode the particular problem.

**Can tiny residuals hide a large error?** For [eight linked trienes](fiber-connected/) a second assignment of normals differs by at least 1/4 in maximum distance while every equation is satisfied to within 2⁻¹³¹⁰⁷².

The observations and admissible geometries are specified mathematically. These results leave molecular stability, physical instruments and universal chemical interpretation open.

## Select a study

| Question | Lean entry point | Direct checks | Reproduction |
|---|---|---:|---|
| [Four counts and the 1,470-site limit](four-counts/) | [RouteResults](lean/TetraStereo/Combinatorics/UniversalRouteResults.lean) | 22 | [ZIP](four-counts/reproduction.zip) |
| [Ring exchanges, prime clocks and parity](research/) | [RecoverResults](lean/TetraStereo/Combinatorics/UniversalRecoverResults.lean) | 50 | [ZIP](research/reproduction.zip) |
| [Can two returns share a witness?](internal-returns/) | [InternalResults](lean/TetraStereo/Combinatorics/UniversalInternalResults.lean) | 87 | [ZIP](internal-returns/reproduction.zip) |
| [Limits a motion need never reach](cluster-sets/) | [LandingResults](lean/TetraStereo/Combinatorics/UniversalLandingResults.lean) | 112 | [ZIP](cluster-sets/reproduction.zip) |
| [A monotone hinge that keeps switching](moving-profiles/) | [FlowResults](lean/TetraStereo/Combinatorics/UniversalFlowResults.lean) | 76 | [ZIP](moving-profiles/reproduction.zip) |
| [One pose versus a continuous motion](motion-cores/) | [CoreResults](lean/TetraStereo/Combinatorics/UniversalCoreResults.lean) | 86 | [ZIP](motion-cores/reproduction.zip) |
| [Joint tests of energy constraints](energy-orders/) | [PriceResults](lean/TetraStereo/Combinatorics/UniversalPriceResults.lean) | 69 | [ZIP](energy-orders/reproduction.zip) |
| [One hinged chain for all joint rates](moving-rates/) | [RayResults](lean/TetraStereo/Combinatorics/UniversalRayResults.lean) | 43 | [ZIP](moving-rates/reproduction.zip) |
| [Common errors in a triene network](fiber-network/) | [OrbitNetworkResults](lean/TetraStereo/Combinatorics/UniversalOrbitNetworkResults.lean) | 35 | [ZIP](fiber-network/reproduction.zip) |
| [Eight rings hide a large error](fiber-connected/) | [OrbitConnectedResults](lean/TetraStereo/Combinatorics/UniversalOrbitConnectedResults.lean) | 73 | [ZIP](fiber-connected/reproduction.zip) |
| [A triene realizes all degrees through four](fiber-triene/) | [ConicResults](lean/TetraStereo/Combinatorics/UniversalConicResults.lean) | 45 | [ZIP](fiber-triene/reproduction.zip) |
| [Arithmetic from six alkene sites](real-fibers/) | [FiberResults](lean/TetraStereo/Combinatorics/UniversalFiberResults.lean) | 26 | [ZIP](real-fibers/reproduction.zip) |
| [A shared direction of degree eight](universal-patch/) | [PatchResults](lean/TetraStereo/Combinatorics/UniversalPatchResults.lean) | 34 | [ZIP](universal-patch/reproduction.zip) |
| [When three poses suffice](universal-pose/) | [PoseResults](lean/TetraStereo/Combinatorics/UniversalPoseResults.lean) | 48 | [ZIP](universal-pose/reproduction.zip) |
| [A common plane for a twisted alkene](universal-twist/) | [TwistResults](lean/TetraStereo/Combinatorics/UniversalTwistResults.lean) | 30 | [ZIP](universal-twist/reproduction.zip) |

## Evidence and limits

Each ZIP preserves a separate snapshot. The named sources here are exact reading copies of selected modules. For a build, extract the corresponding package separately and follow its instructions. Snapshots can share module names and differ in content. For example, the two `UniversalFiberResults.lean` versions in the six-site and three-site archives have different module comments. The reading copy here comes from the six-site study.

The checks column counts lines beginning with `assert_kernel_only` in the linked entry file. Repeated names and dependencies overlap. The totals do not measure distinct mathematical results. Each archive includes recorded build evidence. The release check verified all 4,613 listed file hashes across the 15 archives and reproduced the [four-count calculation](four-counts/replay.txt). No fresh joint Lean build is claimed.

The [earlier recovery paper](research/) predates the fixed three-count proof. The [four-count paper](four-counts/) studies larger rings and separates its finite theorems from its conditional general converse. Historical novelty and independent mathematical review remain open.
