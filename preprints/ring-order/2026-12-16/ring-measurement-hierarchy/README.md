# No constant measurement order reconstructs all binary rings under affine pooling

[**Download this proof**](reproduction.zip) · [Exact order and both companion studies](../)

[Main Lean statements](../lean/TetraStereo/Combinatorics/FourRiseResults.lean) · [Common-length theorem](../lean/TetraStereo/Combinatorics/FourRiseSpectrum.lean) · [Concrete eight-site reading](COUNTS.md) · [Literature review](LITERATURE.md) · [Verification](REPLAY.md)

## Result

For every even integer s ≥ 4 there are two binary rings that agree on **all invariant polynomial measurements through order s−1** and disagree at order s. Each ring has exactly 2(s−1) marked sites. The rings differ at exactly four positions, even after choosing the best allowed alignment. Their length can be arbitrarily large.

A single length can also exhibit the whole finite hierarchy. For any ceiling K there is a positive integer b such that at every positive multiple of b, one can find a pair for each even s from 4 through K with these properties. Each order can use a different pair.

This answers the worst-case question about the complete observed arrangement. The earlier four-site theorem for identifying a supplied repeating block length concerns a different question. Knowing which source produced an observation can be strictly easier than identifying the observation itself.

## What is measured

The ring is a function from the integers modulo n to two colors. Two rings represent the same configuration if one is obtained from the other by changing index i to a + di, where d is invertible modulo n, and optionally exchanging the colors globally. This permits more relabelings than rotation and reflection.

Choose k offsets with the first fixed at zero. For every start a and every step d, inspect the k bits at a plus d times those offsets. Count the cases with an odd number of marks. Every step is included, even zero and nonunits. Repeated offsets are allowed. At even k, equality of the full collection of these counts is equivalent to equality of all invariant polynomials in the bits of degree at most k. See [FourAverage](../lean/TetraStereo/Combinatorics/FourAverage.lean) and [FourParity](../lean/TetraStereo/Combinatorics/FourParity.lean).

The theorem bounds the number of bits jointly involved in one sample. It allows the entire indexed family of exact totals and arbitrary processing of those totals. It makes no claim about reducing the number of readings, about other symmetries, or about physical realizability.

## Six fails on an explicit pair

Use n = 6,126,120 and the pairwise coprime factors 5, 7, 8, 9, 11, 13, 17. Both words have fourteen marks. They have twelve in common. The first has additional marks at 144,144 and 5,977,976. The second has additional marks at 2,306,304 and 3,819,816.

| Measurement | Outcome |
| --- | --- |
| Full six-site parity record | Equal |
| All invariant polynomials through degree seven | Equal |
| One eight-site parity count | 666,994,848 and 666,994,720 |
| Best possible Hamming distance over allowed views | Four |

Lean proves the equalities through order seven, the first separation at order eight and the minimum distance. Two independent integer calculations verified the specific eight-site count in [COUNTS.md](COUNTS.md). Those two decimal totals are additional computational evidence.

## The principle

Suppose the sites split into r disjoint classes that every change of generator preserves. Suppose that for each class j we can choose one change of generator that makes the two words agree everywhere outside j. Every interaction involving fewer than r sites leaves at least one class untouched. Averaging that interaction over the generators gives the same answer for both words because one can match the entire sampled interaction. A different generator can be used in the proof for each interaction.

This is [Mobile.blind](../lean/TetraStereo/Combinatorics/FourRiseMobile.lean). It holds even for tests required to be invariant only under changes of generator. There is no guarantee that the separate choices of generator agree on their overlaps. The construction makes that failure exact.

## How a signed cycle fits inside one ordinary ring

Take r ≥ 3 pairwise coprime moduli p₀ through pᵣ₋₁, each at least five, and let n be their product. The Chinese remainder theorem gives an independent coordinate for each factor. Let eᵢ be one in coordinate i and zero in the others. Indices on this auxiliary cycle wrap around.

* In the first word mark both signs of every difference eᵢ − eᵢ₊₁.
* In the second word replace the two marks ±(eᵣ₋₁ − e₀) by ±(eᵣ₋₁ + e₀).

Each edge uses a distinct pair of nonzero coordinates. Multiplication by a unit preserves that pair. Independently multiplying a prefix of the coordinates by −1 moves the exceptional relation to any desired edge. This proves the lower bound by the principle above. See [the coordinate construction](../lean/TetraStereo/Combinatorics/FourRiseChart.lean), [the marked sites](../lean/TetraStereo/Combinatorics/FourRiseEdges.lean) and [the switching proof](../lean/TetraStereo/Combinatorics/FourRiseSwitch.lean).

For the upper bound, take the shape consisting of the r positive differences eᵢ − eᵢ₊₁. All its sites are marked in the first word. Suppose a unit step and a translation place it on marks of the second word. In each coordinate the shape takes the three values 0, 1, −1. Its image must lie in the same three-element set. Since the step is invertible and each modulus is at least five, the center is forced to zero. The proof [Chart.pin](../lean/TetraStereo/Combinatorics/FourRiseTranslate.lean) works for composite moduli too.

The remaining multiplier signs must agree around every ordinary edge and disagree across the final edge. No single assignment can do both. Hence this shape has positive unit-step occurrence count in the first ring and zero in the second. See [Chart.absent](../lean/TetraStereo/Combinatorics/FourRiseTwist.lean).

The scanner observes all steps. To recover the distinction for unit steps, scale the offsets by divisors of n and remove the nonunit classes by inclusion and exclusion, as proved in [FourSieve](../lean/TetraStereo/Combinatorics/FourSieve.lean). The two words have the same unbalanced weight. Multiplying the all-marked shape test by a linear factor that vanishes at the complementary weight removes the ambiguity of color choice. Global color reversal makes the next odd degree redundant. The first separating order is therefore the least even integer at least r, proved in [FourRiseWitness](../lean/TetraStereo/Combinatorics/FourRiseWitness.lean) and [FourRiseHierarchy](../lean/TetraStereo/Combinatorics/FourRiseHierarchy.lean). Choosing r = s−1 realizes each requested even order.

## Why four changes are enough

The two signs of the closing edge are replaced by two new sites, giving four changes. No allowed alignment does better. The positive and negative copies of the shape are disjoint, and each must miss at least one mark under every affine alignment. Equal weights force at least two misses in the reverse direction too. The large difference in weights after color reversal excludes a closer complemented match when n ≥ 4r + 4. The construction guarantees that much room. See [FourRiseDistance](../lean/TetraStereo/Combinatorics/FourRiseDistance.lean).

## Many orders at one length

Embed a length-n ring in length mn by multiplying each marked position by m and filling the gaps with zeros. Invertible steps lift through the reduction of units, even when m and n share factors. The lower-order collision survives. For the upper bound, any occurrence of the spaced shape must start in the embedded subgroup because one of its sites is marked. Reducing the occurrence gives one downstairs. The best distance remains four. Taking a common multiple of the finitely many lengths gives [spectrum](../lean/TetraStereo/Combinatorics/FourRiseSpectrum.lean).

## Scope

This establishes unbounded order as the length varies. For each fixed length the previous finite upper bound still applies. The [companion study](../) now characterizes the exact maximum by a finite polynomial calculation. The shortest length forcing each order and the fewest marked sites needed remain open in this work. Historical priority for the combined theorem is unverified.
