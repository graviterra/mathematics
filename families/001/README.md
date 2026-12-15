# 001 · Empty lattice simplices and the logarithmic cyclicity deficit

**How much arithmetic can hide inside a simplex with no extra lattice points?**

Take the tetrahedron with corners (0, 0, 0), (1, 0, 0), (0, 1, 0) and (1, 1, 6). Looking down the third axis, you see the corners of a unit square. Every integer point must project to a corner, and each corner has only one possible height. Yet integer steps along the edges can change height only by multiples of six. Six classes of lattice points remain, distinguished by their height modulo six.

[**Cyclicity ranks of empty lattice simplices and their dilations**](../../preprints/empty-simplices/2026-12-15/manuscript.pdf) · [Guide and open questions](../../preprints/empty-simplices/2026-12-15/) · [Lean entry point](../../preprints/empty-simplices/2026-12-15/lean/TetraStereo/Combinatorics/EmptySimplexResults.lean) · [Replay](../../preprints/empty-simplices/2026-12-15/REPLAY.md)

## The result

An empty lattice simplex has only its vertices as integer points. Its edge vectors generate a lattice. In the tetrahedron above, one generator suffices to cycle through all six classes. The **cyclicity rank** counts how many generators the quotient of the ambient integer lattice by that edge lattice needs at minimum. Write c(d) for the largest such rank in dimension d.

For every d ≥ 1 the [written argument, Theorem 3](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/reslift-note.pdf#page=3) gives

**⌈log₄(d + 1)⌉ ≤ d − c(d) ≤ ⌈log₂(d + 1)⌉.**

There is also an exact description. The deficit d − c(d) is the least dimension r in which, over some prime field of order p, one can choose d + 1 distinct points such that every zero sum of p terms uses the same point p times. Repetition is allowed.

Why does a sum matter? If a nonconstant list of p vertices sums to zero modulo p, its average is an extra integer point. Conversely, the construction lifts a set of residues into a simplex by giving each point outside an affine basis first normalized to zero and the unit vectors a separate coordinate of height p. This forces every integer point to be an average of p vertices.

## What happens when we enlarge the simplex?

Suppose every integer point in dilation j is a sum of j vertices for j = 1 through k, with repetitions allowed. For n vertices and 1 ≤ k ≤ n/2, the maximum rank now falls short of the dimension by order k log(n/k). Near the last possible dilation, [Theorem 2](../../preprints/empty-simplices/2026-12-15/manuscript.pdf#page=2) gives the exact maximum.

Fix 15 vertices, k = 5 and edge quotient (ℤ/5ℤ)². The sixth count is **38,778 or 38,781**. [Both examples](../../preprints/empty-simplices/2026-12-15/data/coordinates.json) exist, and the [classification](../../preprints/empty-simplices/2026-12-15/lean/TetraStereo/Combinatorics/EmptySimplexClassification.lean) proves that the count at six determines the entire sequence.

## The coefficient is a limit

For ordinary empty simplices, divide the deficit by the natural log of the number of vertices. The ratio tends to the infimum of r / log b over all qualifying sets of b ≥ 2 points in r dimensions over all prime fields. The [formula and proof](../../preprints/empty-simplices/2026-12-15/) separate this exact characterization from the numerical interval **0.721347520444 < γ < 1.247109661781**. The upper endpoint imports an external ternary construction. No fixed finite block gives equality.

## What the evidence covers

- **Prior work.** [Abend and Schymura, Question 5.2](https://escholarship.org/content/qt49g6g85x/qt49g6g85x.pdf#page=16) asks about logarithmic growth. [Zakharov, Proposition 1.3](https://arxiv.org/pdf/2002.09892#page=3) supplies a uniform bound on zero sums. The earlier Graviterra argument applies the correspondence to that question. [U03](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/novelty/reviews/U.md#u03) leaves historical priority open.
- **Computation.** The [residue replay](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/lengths.zip) tests [explicit examples](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/papers/data/lengths/reports/residue.json) with 20 and 45 vertices. The asymptotic argument is independent of those searches.
- **Lean.** Four [residue lemmas](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactResidueDescent.lean#L25-L110) include transfer of an affine law from representatives under a closure hypothesis. The [standalone development](../../preprints/empty-simplices/2026-12-15/lean/) proves the correspondence in homogeneous coordinates, the logarithmic bound and the limit. The [review record](../../preprints/empty-simplices/2026-12-15/AUDIT.md) identifies the written steps, including the affine change of coordinates.

## A test in dimension nine

Can ten distinct points in three dimensions over some field of prime order p avoid every nonconstant zero sum of length p? A single example would contradict the proposed maximum c(9) = 5. The [dimension-nine paper](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/sixth-note.pdf) argues for exclusion. Its [computer-assisted steps](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/sixth.zip) and large-prime argument merit independent scrutiny. [Review U08](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/novelty/reviews/U.md#u08)

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
