# One rational step preserves all comparison signs

**Graviterra Mathematics · 15 December 2026**

A strict carrier comparison accepts every positive margin, however small. A finite search may instead test a closed comparison with a small extra margin. How small is enough to preserve the result of the algebraic tests?

**One rational step works throughout the following interval.** Let *H* ≥ 1 be an integer bounding the absolute values of all scaled integer normal coordinates and each nonnegative integer radicand plus one. Write *R* for a radicand. Tightening a designated positive row replaces √<i>R</i> by √(<i>R</i> + <i>e</i>) and makes the inequality inclusive. The increment is inside the square root.

> 0 < <i>e</i> < 1 / (2<sup>92</sup><i>H</i><sup>64</sup>)
>
> ε = 1 / (2<sup>93</sup><i>H</i><sup>64</sup>)

[Gap.comparisons](lean/TetraStereo/Combinatorics/LeapGapResults.lean#L89) proves that the algebraic search gives the same answer at every such *e* as at ε, independently of the number of rows. The signs agree for each pole test, each candidate pair's intersection discriminant and each branch comparison for real intersections. Equality is preserved too. The interval excludes zero, where a tangency can disappear under any positive tightening.

## How to eliminate the unknown margin

1. A [root estimate](lean/TetraStereo/Combinatorics/LeapGapRoot.lean) controls integer polynomials by the sum of the absolute values of their coefficients.
2. [Nested radical comparisons](lean/TetraStereo/Combinatorics/LeapGapCompare.lean) retain the sign information necessary when squaring. The [row bounds](lean/TetraStereo/Combinatorics/LeapGapPair.lean) control the expressions for all candidate pairs, including auxiliary planes.
3. [The search](lean/TetraStereo/Combinatorics/LeapGapSearch.lean) combines these comparisons. A given original witness has some positive slack. Every witness of a positively tightened system satisfies the original requirements. An original witness with very small slack need not survive the specified ε.

## Which implication is conditional?

[Gap.explicit_gap](lean/TetraStereo/Combinatorics/LeapGapResults.lean#L102) converts existence of an original unit witness to existence for the single tightened problem and conversely, **assuming** [ClosedSearch](lean/TetraStereo/Combinatorics/LeapGapResults.lean#L83). That premise requires the closed geometric feasibility problem and algebraic search to agree throughout the interval. The unconditional comparison theorem alone does not establish this geometric enumeration result. Scaling arbitrary rational inputs and the running time of a concrete implementation are also outside this package.

## Verification and citation

The 8 new Lean modules contain 36 explicit kernel-authority checks. A separate Lean kernel replay matched all 9 project modules in the dependency closure. An independent agent reviewed the claims and their hypotheses. External expert review and historical priority remain open.

[How to reproduce](REPLAY.md) · [Replay log](evidence/kernel-replay.log) · [Archive contents](SHA256SUMS)

Suggested citation — Graviterra. *One rational step preserves all comparison signs*. Graviterra Mathematics, 15 December 2026. Include the repository revision and theorem name. The original exposition is licensed under CC BY 4.0 and the Lean sources under [Apache 2.0](lean/LICENSE). Third-party dependencies retain their own terms.
