# An explicit prime cutoff in dimension five

**For every prime *p* > T(106), the largest five-dimensional set with no mixed zero sum of length *p* has exactly *L*(5) elements.** Here *L*(5) is the largest vertex count of a hollow rational polytope in dimension at most five. The cutoff is given below by a finite recurrence.

[Theorem in Lean](lean/TetraStereo/Combinatorics/ShortExactResult.lean) · [Proof guide](PROOF.md) · [Verification](REPLAY.md) · [Download the full replay](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/threshold-2026-12-16/reproduction.zip)

## What stops changing?

Choose a set of five-coordinate vectors modulo *p*. Draw *p* vectors with repetitions allowed. A list is mixed if it uses at least two different vectors. Write *w*(*p*, 5) for the largest size of a set for which no mixed list sums to zero.

The [geometric definition in Zakharov’s paper](https://arxiv.org/pdf/2002.09892#page=4) tests each point in the smallest face containing it. Use integer combinations of the vertices of **that face** with coefficients summing to one. A polytope is hollow when the only points passing this test are vertices.

The [dimension-five case of Conjecture 1.6](lean/TetraStereo/Combinatorics/ShortExactResult.lean#L111) now has an explicit sufficient bound. For every prime above it,

> **w(p, 5) = L(5).**

The [qualitative proof](https://github.com/graviterra/mathematics/tree/6c64d0fce0300a42effd6cc60604ab2708399fa7/preprints/zakharov/2026-12-15/) already established eventual equality. The advance here is that the cutoff works **in both directions** and requires no input from an unknown maximizing polytope.

## How large is the bound?

Start at 6000 and apply the middle line 106 times. The last line specifies the strict threshold.

    t(0)   = 6000
    t(i+1) = 5 · (2^t(i))² + 7 · 2^t(i) + 3
    T(r)   = max(2^1048576, 2^(2685 · 2^t(r)))

The [recurrence in Lean](https://github.com/graviterra/mathematics/blob/4a2aaa8803f7063aa78c6da37a6402b03d7b3b75/preprints/zakharov/transport-2026-12-15/lean/TetraStereo/Combinatorics/ShortTransportBound.lean#L14) defines an enormous integer. The number 106 counts free coordinate values in a finite witness. The proof does not require expanding T(106).

## Why local information suffices

Imagine testing each mixed list separately. For each list, choose an affine function that takes prime-field values on the listed points and gives a nonzero sum. Requiring those values on **every point** can break the test on the original drawing. The key question is whether some globally successful arrangement exists in the same field with the same number of labels. The points may move.

The proof shows that it does under the following conditions. Each statement applies in every finite extension of the prime field. There is no label-count hypothesis.

| Input for the local test | Sufficient prime bound | What the proof supplies |
|---|---|---|
| Each coordinate is an integer of absolute value at most 2<sup>2685</sup> interpreted in the field, or one of *r* shared field elements, *r* ≥ 1 | *p* > T(*r*) | [A globally successful arrangement](lean/TetraStereo/Combinatorics/ShortExactResult.lean#L77) with the same labels |
| Arbitrary coordinates | *p* > T(630) | [The same conclusion](lean/TetraStereo/Combinatorics/ShortExactResult.lean#L96) |

In the decisive range of 43 through 53 labels, the [two normalized existence tests](lean/TetraStereo/Combinatorics/ShortExactResult.lean#L116) agree for every prime *p* > T(106) in the specified finite extension. Each test allows 106 free values. A successful replacement may change the coordinates and the witnessing functions.

## Scope

Lean checks the equality without giving the common number, the least cutoff or a classification in all dimensions. The [43-point question](https://github.com/graviterra/mathematics/tree/4a2aaa8803f7063aa78c6da37a6402b03d7b3b75/preprints/zakharov/transport-2026-12-15/) remains open in this development.

Graviterra research with ChatGPT Astra. This is a machine-checked research release. Independent mathematical review and assessment of historical novelty remain open.
