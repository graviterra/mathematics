# How one exact reading can encode a whole ring chain

**Graviterra Mathematics · 15 December 2026**

Think of three rings. Each component of a fitted unit normal solves a quadratic equation. A single squared measurement has degree four. **Adding one selected measurement from each ring gives a number of degree 64.** With exact arithmetic it generates the same field as all 18 readings. Recovering the coordinates of the oriented normals takes a larger field of degree 512.

For any positive number *n* of rings, [the theorem](lean/TetraStereo/Combinatorics/LeapRailResults.lean#L71) proves the following in a fixed rational frame.

| Quantity | Degree over the rationals |
| --- | --- |
| One normal component | 2 |
| One of six squared readings at a ring | 4 |
| All measured squares, or all projector entries | 4<sup><i>n</i></sup> |
| One weighted sum, one selected reading per ring | 4<sup><i>n</i></sup> |
| All oriented normal components, or their sum | 8<sup><i>n</i></sup> |

The weights can be **any nonzero rational numbers**, one per ring. This restriction matters. A zero coefficient can discard a whole ring. Even using all six readings at a ring can give a rational linear combination, since the trace of a unit normal's projector is one.

## The geometric setup

A normal is a unit vector representing a direction. Its projector is the three-by-three matrix made of all pairwise products of its components. Reversing the normal preserves that matrix. The six [normalized squared projections](lean/TetraStereo/Combinatorics/UniversalOrbitChainMeasure.lean#L83) recover it in the given frame. The [fitting equations](lean/TetraStereo/Combinatorics/LeapRailGeometry.lean#L85) also impose the signs of the carrier projections at each of three sites. Together the tests select exactly one field of normals.

Start with *x* = 78 / 2<sup>18</sup>. The three squared components at each ring are (1 + 4*x*)/3, (1 + 5*x*)/3 and (1 − 9*x*)/3. They sum to one. Pass the following value to the next ring.

> 3*x*(1 + 4*x*)(1 + 5*x*)(1 − 9*x*) / 4096

This repeated quartic equation is an explicit measurement constraint. Chemical connectivity by itself supplies no such relation.

## Why the degrees grow

1. [The integer recurrence](lean/TetraStereo/Combinatorics/LeapRailSeed.lean) keeps each denominator a power of two. The residual numerators are 5 or 6 modulo 7. Neither is a square residue, and 2 is a square residue. Each numerator therefore has an odd prime factor of odd multiplicity.
2. [The private prime lemma](lean/TetraStereo/Combinatorics/LeapRailMarks.lean#L161) shows that such a factor can mark one component without marking any other. The recurrence carries it into every later seed numerator, so it cannot divide a later residual numerator. This forces [independent square classes](lean/TetraStereo/Combinatorics/LeapRailResults.lean#L40).
3. Independent algebraic sign changes give eight choices per ring. Simultaneously negating all three components leaves the projector unchanged, leaving four different projectors. These are algebraic conjugates. The fitted signs still pick a unique real solution.
4. [The lower bound for the sum](lean/TetraStereo/Combinatorics/LeapRailConjugates.lean) separates these choices even after adding the selected readings. [The matching upper bound](lean/TetraStereo/Combinatorics/LeapRailUpper.lean) uses two products sharing a nonzero component to generate the projector of each ring.

## What this tells a chemist

A short specification can force very complicated exact numbers even when each local measurement is simple. Algebraic degree measures the size of the field required for exact arithmetic. It gives no guarantee that a finite-precision experiment could recover the individual readings from their sum. The model prescribes the observer equations, frame and carrier order. Physical stability and chemical priorities are separate questions.

[Independent agent review and counterexamples](evidence/review.md) · [Definitions and proof](lean/TetraStereo/Combinatorics/LeapRailResults.lean)

## Verification and citation

The 8 new Lean modules contain 23 explicit kernel-authority checks. A separate Lean kernel replay matched all 115 project modules in the dependency closure. An independent agent reviewed the claims and their hypotheses. External expert review and historical priority remain open.

[How to reproduce](REPLAY.md) · [Replay log](evidence/kernel-replay.log) · [Archive contents](SHA256SUMS)

Suggested citation — Graviterra. *How one exact reading can encode a whole ring chain*. Graviterra Mathematics, 15 December 2026. Include the repository revision and theorem name. The original exposition is licensed under CC BY 4.0 and the Lean sources under [Apache 2.0](lean/LICENSE). Third-party dependencies retain their own terms.
