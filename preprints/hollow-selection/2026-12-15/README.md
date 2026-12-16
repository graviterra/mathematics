# How many labels must a zero-sum test inspect?

**Graviterra Mathematics · 15 December 2026**

Suppose a label offers several possible vectors. We want to pick one vector for each label without creating a forbidden zero sum. Can we first certify that every small group of labels is safe?

In a vector space over the field of *p* elements, call a set **hollow** if the only *p* vectors from the set that add to zero are *p* copies of the same vector. Repetitions are allowed. For *p* = 3, this excludes triples of different points on a line. A support is the set of choices offered by one label. All supports below are nonempty and pairwise disjoint.

**A ternary example of the conclusion.** Choose a counting precision of 3<sup>10</sup> and a budget of 100 hollow sets. The theorem gives a finite family where every pair of supports has a hollow union, and the modular counts pass. Yet even 100 hollow sets together miss an entire support. The existence proof does not specify a small dimension for this example.

## The sharp threshold

[Selection.sharp](lean/TetraStereo/Combinatorics/LeapSelectionSharp.lean#L27) proves that for every odd prime *p* and any positive integers *s* and *C*, one finite family in some dimension has all these properties simultaneously.

- Every union of at most *p* − 1 supports is hollow.
- For each ordered list of *p* labels, count the zero-sum choices of one vector per occurrence. The count is 1 modulo *p*<sup>*s*</sup> when all labels agree and 0 otherwise.
- Every collection of *C* hollow sets leaves at least one support untouched. In particular there is no hollow selection of one representative per label.
- Some union of exactly *p* supports fails the test.

The family can depend on all three parameters. In particular a vanishing residue can conceal a positive count. The conclusion does not assert that one finite family defeats all budgets or all precisions.

[Selection.every_selection](lean/TetraStereo/Combinatorics/LeapSelectionSharp.lean#L11) proves the converse at the next testing depth. Any forbidden tuple involves at most *p* distinct labels. If the union for each such group is hollow, all chosen points in a zero sum must be identical. Disjointness then forces all their labels to agree. This proves sufficiency of the union test for every selection.

## Proof guide

1. [Force a monochromatic nonconstant zero sum](lean/TetraStereo/Combinatorics/LeapColor.lean#L92). For a prescribed linear bound on the number of colors, the proof finds a dimension in which no coloring avoids one. The [ternary case](lean/TetraStereo/Combinatorics/LeapSelectionTernary.lean#L175) uses a separate polynomial estimate. In dimension 3ℓ, a hollow set of size *h* satisfies *h* · 16<sup>ℓ</sup> ≤ 4 · 343<sup>ℓ</sup>. The ambient space has size 27<sup>ℓ</sup>, so the density falls exponentially.
2. [Separate repeated labels](lean/TetraStereo/Combinatorics/LeapHJ.lean#L251). A succession of applications of the Hales–Jewett theorem gives a finite lift. Every nonconstant zero sum upstairs uses distinct vertices. For any coloring upstairs, one coloring downstairs simultaneously lets every nonconstant zero sum lift with its colors preserved.
3. [Arrange cancellation](lean/TetraStereo/Combinatorics/LeapSelectionCount.lean#L175). Extra coordinates distinguish choices by the first place where an ordered tuple varies. The [factorial products](lean/TetraStereo/Combinatorics/LeapSelectionSlots.lean#L135) that count permutations within two groups are invertible modulo the prescribed prime power. This permits multiplicities that cancel the unwanted counts.
4. [Combine the coordinates](lean/TetraStereo/Combinatorics/LeapSelectionAssembly.lean#L25). If *C* hollow sets hit all supports, select a witness for each label and color it by the index of its covering set and its auxiliary role. The lift forces a forbidden zero sum within one of those sets.

The [definitions](lean/TetraStereo/Combinatorics/LeapSelectionLift.lean#L21) distinguish counting occurrences independently from choosing one representative per label. This is a finite-field result. It makes no claim that a given chemical system realizes the abstract supports.

## Verification and citation

The 10 new Lean modules contain 38 explicit kernel-authority checks. A separate Lean kernel replay matched all 13 project modules in the dependency closure. An independent agent reviewed the claims and their hypotheses. External expert review and historical priority remain open.

[How to reproduce](REPLAY.md) · [Replay log](evidence/kernel-replay.log) · [Archive contents](SHA256SUMS)

Suggested citation — Graviterra. *How many labels must a zero-sum test inspect?*. Graviterra Mathematics, 15 December 2026. Include the repository revision and theorem name. The original exposition is licensed under CC BY 4.0 and the Lean sources under [Apache 2.0](lean/LICENSE). Third-party dependencies retain their own terms.
