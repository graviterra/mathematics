# Graviterra | Gaussian reconstruction checkpoint

**Paused 22 December 2026.** This is the status guide for the [research notes](README.md), [proof index](INDEX.md) and [Lean workspace](formal/README.md). Earlier notes also discuss written arguments. Use the hypotheses of the linked Lean statements for the scope of the checked results.

## What is settled

The original question distinguished two notions of being scalar. In the fixed arithmetic realization the shear $U$ has normalized rank distance **one** from every ordinary scalar. Yet on the same rational vector space, for all but countably many ordinary scalars $M_c$, an involution exchanges $U$ and $M_c$, preserving every observed relation and commuting with the 168 frame permutations. Transporting the arithmetic table by that involution changes which operator is central. Consequently **the observed Gaussian relations do not identify the original scalar action**.

| Independently replayed result | Lean entry point |
|---|---|
| Concrete involution for each cofinal ultrafilter, maximal scalar distance, reversal of centrality | [Exchange](formal/TetraStereo/Gaussian/ScalarIntrinsic.lean) · [Distance](formal/TetraStereo/Gaussian/ScalarMaximal.lean) · [Transport](formal/TetraStereo/Gaussian/ScalarRealization.lean) |
| Exact vector orbit criterion for an ordinary candidate, and score tests for an arithmetic operator | [Vectors](formal/TetraStereo/Gaussian/ScalarVectorOrbit.lean) · [Operators](formal/TetraStereo/Gaussian/ScalarAllOperators.lean) |
| Rigidity of invariant reduced subrings and transfer for the physical frame diagrams | [Ring](formal/TetraStereo/Gaussian/ScalarIntrinsicRing.lean) · [Frames](formal/TetraStereo/Gaussian/ScalarPhysicalRings.lean) |
| The real degree law and two twelve-copy operators with identical integer profiles and different prediction rates | [Law](formal/TetraStereo/Gaussian/ScalarSevenLaw.lean) · [Example](formal/TetraStereo/Gaussian/ScalarRealTwelve.lean) |
| Tensor reconstruction over any field for nonempty finite subspace families, with sharp degree governed by the number of maximal members | [Classification](formal/TetraStereo/Gaussian/TensorDetection.lean) · [Sharpness](formal/TetraStereo/Gaussian/TensorDetectionTwoFamilies.lean) |

The original tensor statement requires a convention at the empty family. Its positive-degree data equal those of the singleton family containing the zero subspace.

### The remaining coefficient question

For the observed diagram $D$, each old relation $Z$ and tuple $v\notin Z$ determine a countable local field $K(v,Z)$. [Selection.local_criterion and visible_all](formal/TetraStereo/Gaussian/ScalarLocalSelected.lean) give
$$
 U\sim_D M_c\quad\Longleftrightarrow\quad
 c\text{ is transcendental over every }K(v,Z),
 \qquad B=\bigcap_{v,Z}K(v,Z).
$$
Transcendence over the intersection alone does not follow as a sufficient condition by this argument. [Seven.coefficient_solution](formal/TetraStereo/Gaussian/CentralPartitionSeven.lean) proves the single-field criterion **assuming** `Directions` or both `Events` and `FullMass`. The same file gives an unconditional cyclic test. Establishing the extra hypotheses in this realization and determining whether $B=\mathbb Q$ are open here. The field used in Lean is `Dyadic.Field2`, constructed from compatible residues.

## What compiled in the latest work

[Seven.one_orbit](formal/TetraStereo/Gaussian/ProbabilityMaskOneOrbit.lean) places an interval of operators on the original Gaussian space in one orbit under rational changes of coordinates preserving $D$. Each has the same integer observations of the degree curve, $G_a(m)=(5m/6-2)_+$ for positive integers $m$. Their optimal prediction rates fill $[5/12,1/2]$. The real curve within the family is
$$
 G_a(q)=(qa-1)_+ + (q(5/6-a)-1)_+,\qquad
 G_a(12/5)=12a/5-1.
$$
Thus one fractional observation determines $a$ within this family. Agreement of these integer samples is weaker than agreement of all projected scores. See [the band](formal/TetraStereo/Gaussian/ProbabilityMaskBand.lean) and [calibration](formal/TetraStereo/Gaussian/ProbabilityMaskOneOrbit.lean). These modules passed bounded compilation. A fresh combined run was intentionally stopped during its build at target 321 of 331. It supplies no independent replay certificate.

## Where to resume

The unfinished target is a **single isometric choice of representatives** for the entire triangle $a,b\ge0$, $a+b\le1$. Let $s$ denote the projected score of any fixed old experiment. Seek operators with
$$
 s(X_{a,b})=a\,s(I)+b\,s(2I)+(1-a-b)s(U),
 \qquad
 \operatorname{rk}(X_{a,b}-X_{c,d})=\max(|a-c|,|b-d|).
$$
The two pieces below passed bounded Lean compilation separately.

* [Hypotheses.upper](formal/TetraStereo/Gaussian/ProbabilityPlaneFormula.lean) proves the rank upper bound for `solution`. Synchronized rows use the two thresholds $a+b$ and $|a-b|$. On generic pairs a [square-zero correction](formal/TetraStereo/Gaussian/ProbabilityPlanePair.lean) makes the pair $(U,U+1)$ agree with $(I,2I)$ on the diagonal. The diagonal accounts for half the rank of the pair.
* [Hypotheses.scores](formal/TetraStereo/Gaussian/ProbabilityPlaneScores.lean) proves the four-term score formula for `initial`, with equal generic weights on $U$ and $U+1$. [The rank cost per call](formal/TetraStereo/Gaussian/ProbabilityMaskMetric.lean) holds in general.

**The missing bridge is from `initial` to `solution`.** Instantiate [Exchange.inverse and Exchange.change](formal/TetraStereo/Gaussian/ProbabilityPlaneLocal.lean) with `tail` and `bias`, using orthogonality. Apply `stabilized`, `act_response` and `rank_act` to transport projected scores through the arithmetic unit. Certify [Selection.shift](formal/TetraStereo/Gaussian/ProbabilityShift.lean) to replace the $U+1$ term by $U$. Then apply the identity and doubling probes for the reverse rank inequality. The assembled isometry is still a target. It needs the specific generic action. Under the abstract upper-bound hypotheses alone, $U=I$ would collapse the two points $(0,0)$ and $(1/2,1/2)$.

### Other paused branches

* `ProbabilityWeights` concerns the converse for arbitrary operators satisfying the score equations. The core and numerical bounds compiled. The remaining 12 files are drafts. Recheck `ProbabilityWeightsEigens` after its last edit and use `ProbabilityWeightsBinary` and `ProbabilityWeightsNearest` as entry points.
* `ScalarNegative` and `ScalarPolarity` address the row version of the degree curve and duality. The five-copy separation example and its exact profiles still need a clean test after edits.
* `MatrixSlots` supplies prefix matrices and a spare commuting action. Restart the lift at [Extension](formal/TetraStereo/Gaussian/MatrixSlotsExtension.lean). The proposed converse for the relative separation theorem uses tests with central coefficients, which may exceed the original observation language.

## Verification record

At pause, **673 distinct Lean modules** in 32 overlapping replay snapshots matched their current source hashes and the recorded checker lists. The 2,787 distinct axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The [last replay](formal/evidence/partition/replay.log) checked all 245 modules in its [manifest](formal/evidence/partition/sources.sha256). The source folder contains 835 modules in total. A bounded compile by itself is weaker than replay by the separate checker. Drafts are outside the replay claim. For future checks use the [bounded replay instructions](formal/README.md) and inspect a plan first. This workspace is a local ignored research export. No publication or Git commit is implied.
