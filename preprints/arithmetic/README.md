# Arithmetic reconstruction under symmetry

**Family 020 · Research notebook, 14–15 December 2026**

[Seven readings and one prime](../../families/020/) · [Illustrated guide](../../ARITHMETIC.pdf) · [23 findings](notes/DISCOVERIES.md) · [All 293 numbered notes](notes/NOTE_INDEX.md) · [Download the study](../../verification/packages/arithmetic.zip)

The investigation began with a question about ring geometry. If each pair of conditions admits a solution, can one object satisfy all of them? In arithmetic the object can be a single prime that must account for several observations. [The starting example](notes/05-origins.md) and [the coordinate essay](notes/prime-axes.md) describe the connection.

The [proof guide](../../formalizations/arithmetic/) connects the arithmetic to [musical shifts](../../families/008/ARITHMETIC.md), [a common prime witness](../../families/011/ARITHMETIC.md) and [counts of optimal ring assignments](../../families/018/ARITHMETIC.md). These additions are outside the archived notebook.

## Choose a question

| Question | Start here | What to check |
|---|---|---|
| How much would a yes/no answer tell us? | [Binary signatures](notes/01-signatures.md) · [Query bound](notes/02-linear-reduction.md) · [Counterexample](notes/07-counterexamples.md) | A decoder can require answers that are expensive to obtain. |
| Can a coarse observation preserve a hidden period? | [Interference](notes/49-loudness.md) · [Individual frequencies](notes/50-individual-frequencies.md) · [Short sums](notes/52-short-sums.md) | The comparison is supplied at selected frequencies. |
| When do short descriptions work? | [Blind trials](notes/138-blind-trials.md) · [Width rule](notes/143-width-square.md) · [Cofactor bound](notes/157-small-line.md) | The exponent $1/6$ in note 157 bounds a candidate count. |
| Which averaging operation isolates a prime? | [External reference](notes/193-external-reference.md) · [Contrast](notes/194-direction-contrast.md) · [Integer formula](notes/196-interval-masses.md) | Labels on the same line remain grouped. Zero labels cancel. |
| What survives a failed test? | [Repeated square roots](notes/223-dyadic-saturation.md) · [Hidden signs](notes/245-quartic.md) · [Short relations](notes/244-support-size.md) | Finding a useful list of relations or an extra square root is a separate problem. |
| How short can the measurements be? | [Two prefixes](notes/279-dyadic-prefixes.md) · [One prefix per modulus](notes/290-one-prefix.md) · [Binary information](notes/292-first-endpoint.md) | The last projection test has finite evidence and an open generalization. |
| How much work does the calculation take? | [Aligned positions](notes/203-aligned-masses.md) · [Limits of power searches](notes/286-power-obstruction.md) · [Mean cost](notes/293-mean-batches.md) | Specify the input distribution and the source of the measurements. |

## Two different time bounds

For the coordinate systems of [note 196](notes/196-interval-masses.md), the deterministic construction in note 203 gives a worst-case bound of $\widetilde O(N^{1/5})$. Note 293 derives a mean bound of $\widetilde O(N^{1/6})$ for a product of two distinct primes of equal bit length. Fix one prime and draw the other uniformly among the remaining primes of that width. The algorithm knows the width promise and has a slower fallback. It finds a split before calculating the means. Both displays suppress polynomial factors in the input bit length and coordinate parameters.

Both bounds are exponential in the bit length of $N$. The notes leave the universal classical polynomial-time problem open. The [detailed research record](notes/README.md) includes earlier proposals, negative results and the hypotheses needed to interpret subsequent refinements. The collection makes no claim of peer review or historical priority. The [separate Lean development](../../formalizations/arithmetic/) checks selected arguments in notes 01, 194 and 196 and extends the decoder and converse. The time bounds and the 9b query count remain written arguments.

## Evidence and provenance

The [experiment register](notes/evidence.csv) contains 526 entries with overlapping populations. [Replay instructions](notes/REPLAY.md) describe inputs, calculations and comparators. Some experiments use known factors to supply measurements or check answers. The [offline checker](../../verification/#check-the-arithmetic-in-family-020) distinguishes the reference calculations from the search itself.

The [public file manifest](notes/SHA256SUMS) covers 293 numbered notes, five supporting documents and 458 data tables, two compressed with gzip. The [ZIP](../../verification/packages/arithmetic.zip) contains the same files and manifest. After extraction, start with `arithmetic/NOTE_INDEX.md`. The original notes keep their numbers. In the public edition note 05 points to published sources and note 118 omits workstation locations.

Cite the numbered note, section, repository commit and any table used. For an experiment include the range and comparator. See [credit and permitted use](../../CITATION.md), [methods](../../METHODOLOGY.md) and the [edition history](../../HISTORY.md).

[All papers and data](../) · [All families](../../CONTENTS.md)
