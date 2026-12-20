# The maximum volume of maximal hollow lattice polytopes

**Lean proof supplement · Michael Reale · Graviterra, California, USA · mreale@graviterra.org**

Lean 4.28.0 · 20 December 2026 · [Software license](LICENSE)

[Readable statement](TetraStereo/HollowLiteral.lean) · [Main theorem](TetraStereo/HollowAverkov.lean) · [Projection threshold](TetraStereo/HollowSharpProjection.lean) · [Reproduction instructions](REPLAY.md)

## Statement to audit

Compare the first 37 lines and the final theorem in [HollowLiteral.lean](TetraStereo/HollowLiteral.lean) with [Averkov’s conventions on pp. 1–2](https://arxiv.org/pdf/1803.04852#page=2) and [Conjecture 8 on p. 10](https://arxiv.org/pdf/1803.04852#page=10). The two Lean statements express the same result. The second statement uses separately defined geometric objects and is deduced from the first. They share one proof of the main estimate.

| Item | Interpretation |
| --- | --- |
| Dimension | d = k + 1 for every natural k. The number of interior lattice points is fixed at zero. |
| Competitors | Finite convex hulls of coordinatewise integer points, with nonempty ambient interior disjoint from the integer lattice. Boundary points are allowed. |
| Maximality | Compare every containing hollow lattice polytope. Full dimension of any enlargement follows by inclusion. |
| Sequence | The sequence starts 2, 3, 7, 43. The function `sylvester k` gives the (k + 1)st term. The expression `Hollow.f 1 k` is that term minus one. |
| Simplex | Convex hull of the origin and intercepts s_d − 1, s₁, …, s_{d−1} on successive axes. The long coordinate is first. |
| Volume | Product Lebesgue measure, finite by compactness. The main theorem uses d! times this volume. The readable statement gives ordinary volume. |
| Equality | The map is an invertible real affine map. It sends the entire lattice onto itself and the example onto the competitor. |
| Attainment | The theorem separately proves that the example belongs to the class and has the displayed volume. |

No condition on the dimension of the Fine interior is an input. In dimension four the intercepts are 42, 2, 3, 7 with normalized volume 1,764 and ordinary volume 73.5. The theorem places no bound on arbitrary hollow polytopes.

## Route through the proof

1. [Definitions and attainment](TetraStereo/HollowAttainment.lean) give the exact class, a maximal example, and its volume. [The small projection theorem](TetraStereo/HollowAverkovReduction.lean) uses a strict inequality if all proper images are too large. A maximal polytope has an interior lattice mark in each proper image.
2. [Eligibility and maximal rank](TetraStereo/HollowMaximalMark.lean) use either a volume bound or strict normalized affine first-moment bounds. [Universal moments](TetraStereo/HollowUniversal.lean) and [the lift](TetraStereo/HollowMarkedLift.lean) cover both alternatives. The [splitting theorem](TetraStereo/HollowSplitGrid.lean) identifies the actual image and product grid without changing volume.
3. [The rank-one estimate](TetraStereo/HollowOneSection.lean) and [higher-rank estimate](TetraStereo/HollowWideSection.lean) force a short central projection. Its endpoints have [controlled denominators](TetraStereo/HollowSectionGap.lean). The [affine subgraph](TetraStereo/HollowSubgraph.lean) and [strict transfer](TetraStereo/HollowMarkedTransfer.lean) raise the rank. [The bound](TetraStereo/HollowAverkovBound.lean) follows once the remaining fibre has dimension one.
4. [Terminal rigidity](TetraStereo/HollowTerminal.lean) and the [preserved zeros in the pivot](TetraStereo/HollowPivotRigidity.lean) yield a simplex base with a lattice basis of contacts. [Weight rigidity](TetraStereo/HollowWeightEquality.lean) identifies its Sylvester data. The [base chart](TetraStereo/HollowBaseMap.lean), [peak height](TetraStereo/HollowPeakHeight.lean), [lattice endpoints](TetraStereo/HollowTerminalIntegral.lean), and [lift of the example](TetraStereo/HollowLiftExample.lean) produce the [classification](TetraStereo/HollowClassification.lean) including low dimensions.

## Additional result

[Hollow.sharp_projection](TetraStereo/HollowSharpProjection.lean) covers dimension at least two and does not require maximality of the input. At or above the threshold, it produces a surjective lattice map to dimension d−1 with no interior lattice points in the image, or proves maximality, equality of volumes and equivalence to the simplex. The lemma `maximal_not_projects` excludes overlap. The attainment clause of [the main theorem](TetraStereo/HollowAverkov.lean) then gives sharpness. The proof is internal to Lean. The manuscript’s shorter argument invokes [Nill and Ziegler](https://arxiv.org/pdf/1101.4292#page=2).

The application to reverse Chvátal–Gomory rank additionally uses the [published characterization](https://arxiv.org/pdf/1211.0388#page=2). That characterization and the reverse-rank corollary are outside this formalization. The projection method and several estimates draw on [Liu, Tang, Tao and Zhang](https://tygerliu.github.io/pub/ZPW-Volume-Conjecture.pdf). The needed estimates are proved here. The full positive-count theorem is outside the scope of the supplement.

## Contributions

Michael Reale directed the research and maintains the project at Graviterra. ChatGPT Astra carried out the mathematical search, formalization and manuscript drafting. AI agents prepared verification materials and performed internal adversarial reviews. These checks do not establish historical priority or replace human peer review.


See the [verification report](verification/README.md) for results, logs and the trust boundary.
