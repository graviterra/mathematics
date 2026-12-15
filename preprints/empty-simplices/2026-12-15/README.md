# Cyclicity ranks of empty lattice simplices and their dilations

**Why can three lattice points settle an infinite sequence?**

Stretch a simplex by factors 1, 2, 3 and so on, and count the integer points at each step. In the two examples below the first five counts agree. At the sixth step they differ by three.

| Example | Dimension | Edge quotient | Points at dilation 6 | Numerator of the counting series |
|---|---:|---|---:|---|
| Standard | 14 | (ℤ/5ℤ)² | **38,778** | 1 + 18t⁶ + 6t⁷ |
| Exceptional | 14 | (ℤ/5ℤ)² | **38,781** | 1 + 21t⁶ + t⁷ + t⁸ + t⁹ |

**These are the only two possible count sequences under the following assumptions.** Take any lattice simplex on 15 vertices with edge quotient (ℤ/5ℤ)². For each j from 1 through 5, every integer point in the j-fold dilation must be a sum of j vertices, allowing repetitions. Divide the indicated numerator by (1 − t)¹⁵. The coefficient of tʲ gives the count at every dilation j. The sixth count determines the series. Different simplices can share a series.

[**Read the 16-page draft**](manuscript.pdf) · [LaTeX](manuscript.tex) · [Coordinates](data/coordinates.json) · [Lean classification](lean/TetraStereo/Combinatorics/EmptySimplexClassification.lean) · [Download the reproduction archive](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/empty-simplices/2026-12-15/reproduction.zip)

## How much arithmetic can emptiness hide?

Take integer steps along differences of vertices. The lattice points you can reach form the edge lattice. Modulo these steps, the ambient lattice splits into a finite group of classes. Its minimum number of generators is the cyclicity rank.

For n vertices write C(n,k) for the largest rank if the sum-of-vertices test above holds through dilation k. The deficit D(n,k) equals n − 1 − C(n,k).

- **Ordinary emptiness.** At k = 1 the deficit lies between ⌈log₄ n⌉ and ⌈log₂ n⌉. This answers the order-of-growth question in [Abend and Schymura, Question 5.2](https://escholarship.org/content/qt49g6g85x/qt49g6g85x.pdf#page=16), following the [earlier residue argument](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/reslift-note.pdf#page=3). Theorem 1 identifies a limiting coefficient.
- **Successive dilations.** The deficit has order k log(n/k) uniformly for 1 ≤ k ≤ n/2. Put s = n − 2(k + 1). A negative s forces the trivial group. For s ≥ 0 and n ≥ 3s² the exact maximum is ⌊n/2⌋ − k.
- **Which primes work?** At k = 13, the least prime supporting a rank-two subgroup drops from 17 to 13 when the vertex count rises from 30 to 31. Theorem 3 gives the conditions for the broader family and the full criterion for two invariant factors in the two rank-two rows.

## What is the leading constant?

Let wₚ(r) be the largest set in an r-dimensional vector space over the field with p elements such that any p entries adding up to zero must all be equal. Entries may repeat. For natural logarithms,

**γ = lim D(n,1) / log n = inf r / log wₚ(r)**

where n tends to infinity and the infimum ranges over all primes p and positive dimensions r. No fixed finite example attains this infimum. Even varying the prime while keeping the dimension bounded cannot approach it arbitrarily closely.

**0.721347520444 < γ < 1.247109661781.** The lower end follows from a uniform bound over every prime. The upper end uses [Qian’s ternary construction](https://github.com/Civitasmass/capset-capacity-w3a/tree/8f0d39c922a89bd0749504c5c2a9edf6077068f1) and its [reported independent replay](https://github.com/teorth/optimizationproblems/pull/733). Section 9 explains why optimizing a single finite construction cannot determine γ. Its exact numerical value remains open.

## What can I check?

[Proof entry point](lean/TetraStereo/Combinatorics/EmptySimplexResults.lean) · [Replay instructions](REPLAY.md) · [Review notes and limits](AUDIT.md) · [Checksums](SHA256SUMS)

Lean works in homogeneous lattice coordinates. Section 10 maps statements to declarations. The conversion from arbitrary vertex coordinates, part of the higher-rank prime argument and the analysis in Section 9 use written proofs. The exact finite comparisons have separate Python replays.

Graviterra Mathematics · 15 December 2026 · Directed by M. Reale, Ph.D., in collaboration with ChatGPT Astra. Draft for review. The [software license](lean/LICENSE) accompanies the Lean source package.
