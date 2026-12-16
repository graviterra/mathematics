# Arithmetic from the squared projections of connected triene rings

**Graviterra Mathematics · 15 December 2026**

**How can a chain of rings multiply two numbers?** The measurements are squared projections. With the carrier signs fixed, one ring can represent a small signed number and its square. Two such rings give the familiar identity

> 4<i>xy</i> = (<i>x</i> + <i>y</i>)<sup>2</sup> − (<i>x</i> − <i>y</i>)<sup>2</sup>.

The real challenge is making this work again and again on the same chain without losing the signs, adding solutions or changing the way measurement errors scale. [Circuit.chain](lean/TetraStereo/Combinatorics/LeapGateResults.lean#L19) proves that a single layout works for all the conclusions below.

## What can be represented?

Take *n* inputs in the closed box [−1, 1]<sup><i>n</i></sup>. A [straight-line circuit](lean/TetraStereo/Combinatorics/LeapGateCircuit.lean#L19) builds new quantities using rational constants, addition, rational scaling and multiplication. A computed value can feed several later operations.

If there are *b* multiplications, the construction uses **<i>n</i> + 2<i>b</i> ring slots**. For example, computing <i>x</i><sup>2</sup><i>y</i> from two inputs uses two multiplications and six slots by this construction. The bound need not be optimal. It does not charge for rational coefficients, long connections, or the number of affine rows.

Each ring carries a variable unit normal. The atom coordinates stay fixed. The bond graph connects the rings, and each triene supplies six [squared projection readings](lean/TetraStereo/Combinatorics/UniversalOrbitChainMeasure.lean#L83). Affine equations can combine readings from distant rings. A zero-slot circuit has only a vacuous connectivity statement.

## Making a square and then a product

1. Three [linear combinations of readings](lean/TetraStereo/Combinatorics/LeapGateChart.lean) give <i>H</i>, <i>X</i> and <i>S</i>. The identity <i>HS</i> = (9/25)<i>X</i><sup>2</sup> holds on the measured field. Pinning <i>H</i> to 9/25 gives <i>S</i> = <i>X</i><sup>2</sup>.
2. The signed carrier tests choose the intended branch for the driven value |<i>X</i>| ≤ 1/8. Every exact encoded normal has normalized carrier projection greater than 63/100. At zero input the layout returns to its reference field.
3. For a [product](lean/TetraStereo/Combinatorics/LeapGateProduct.lean#L36), subtract the two rational reference values, then scale the sum and difference into the permitted range. The difference of the two squares gives the centered product up to a known factor. Affine terms restore the original product.
4. [Induction on the circuit](lean/TetraStereo/Combinatorics/LeapGateCircuit.lean#L70) retains earlier readings and appends the two new slots at each multiplication.

## What transfers to the chain?

- **Exact solutions.** Each input in the box has a unique valid field with that decoded input and zero structural residuals. Its output is the circuit value. The encoding and its inverse on the image have finite Lipschitz constants.
- **Continuous paths.** Any condition on input and output paths can be carried between the circuit and legal fields on the same time domain. See [Realizes.motion](lean/TetraStereo/Combinatorics/LeapGateMotion.lean#L81).
- **Error bounds.** Keep unit lengths and carrier signs exact. If the structural rows and input discrepancies are at most *d* relative to a box input, the field and report errors are bounded by *Kd* and *Ld* for circuit-dependent constants. The [input test](lean/TetraStereo/Combinatorics/LeapGateLayout.lean#L25) is essential.
- **Recovery exponents.** For each exponent 0 < α ≤ 1 the same small-error power bound holds on both sides or fails on both sides. This applies to [pairs of nearby reports](lean/TetraStereo/Combinatorics/LeapGateHolder.lean#L52) and [distance to an exact target fiber](lean/TetraStereo/Combinatorics/LeapGateFiber.lean#L27). Decoded box membership and the specified domain predicates stay exact. These equivalences do not assert that an optimal exponent exists.

## Physical scope

The theorem encodes a computation as equations on an idealized measurement system. The observer supplies the affine constraints. It leaves open how to implement those connections physically, how a system would reach a solution and how noise would propagate through a fabricated device. No rates of operation, energy costs or chemical stability follow.

[Review of the construction and counterexamples](evidence/review.md) · [Full statement](lean/TetraStereo/Combinatorics/LeapGateResults.lean)

## Verification and citation

The 12 new Lean modules contain 30 explicit kernel-authority checks. A separate Lean kernel replay matched all 111 project modules in the dependency closure. An independent agent reviewed the claims and their hypotheses. External expert review and historical priority remain open.

[How to reproduce](REPLAY.md) · [Replay log](evidence/kernel-replay.log) · [Archive contents](SHA256SUMS)

Suggested citation — Graviterra. *Arithmetic from the squared projections of connected triene rings*. Graviterra Mathematics, 15 December 2026. Include the repository revision and theorem name. The original exposition is licensed under CC BY 4.0 and the Lean sources under [Apache 2.0](lean/LICENSE). Third-party dependencies retain their own terms.
