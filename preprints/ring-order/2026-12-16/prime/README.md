# When eight sites suffice on a prime ring

[**Later result**](../../2026-12-21/) · The universal upper bound has improved from eighteen to twelve. The original result and its archive remain available below.

[**Download the 350-module proof**](reproduction.zip) · [Lean results](../lean/TetraStereo/Combinatorics/FourLawPResults.lean) · [31-site certificate](../lean/TetraStereo/Combinatorics/FourLawPExample.lean) · [Reproduction guide](REPLAY.md)

**Every prime length admits measurement order 18. At length 31, a particular word with 15 marked sites is identifiable at order eight, even though combining the two independent reconstruction guarantees requires a budget of 18.** Lean verifies both statements at the same length. This comparison separates the cost of a proof strategy from the information needed for one reference word.

The ring is a binary word on the residues modulo n. We identify translations, multiplication by a unit and optional global exchange of the two colors. A reading counts odd parity across starts and steps for one list of offsets. Order k refers to the number of positions in a reading. The theorem uses the complete noiseless table at that order. Eight positions can require many readings.

## A certificate that uses the reference word

Give each site a sign of +1 or −1. Let C(j) be the sum over all i of the sign at i times the sign at i+j. A reference word qualifies if an affine combination

    S(d) = c + sum_j b(j) C(jd)

equals one at exactly two unit steps and zero elsewhere. Solve this linear system on the reference word alone. Since C(j) = C(−j), the two steps are opposite at odd prime length. This condition can fail. A constant word, for example, has constant C and cannot select two steps when p ≥ 5.

[The eight-site theorem](../lean/TetraStereo/Combinatorics/FourLawPEight.lean) holds for **every** qualifying word of **every** odd prime length, against **every** binary rival. The rival need not come with a certificate.

1. The weight data orient the colors because an odd ring has no tied color counts. Every step sum used below is affine invariant once the colors have been oriented.
2. The [selector](../lean/TetraStereo/Combinatorics/FourLawPSelect.lean) costs two sites. On the reference, the sum over d of S(d)²(S(d)−1)² vanishes. Its cost is eight. A tied rival has the same sum, so every term vanishes and its selector is also binary. The first moment fixes the count at two. [Transfer proof](../lean/TetraStereo/Combinatorics/FourLawPTransferTwo.lean)
3. At each selected step form a row of all registered correlations through order three. The selector times an entry costs at most five. The selector times a pair of entries costs at most eight. The column sums and cross moments determine the two rows up to exchange. If one column distinguishes the rows, its cross moments consistently label every other column. If no column does, the rows coincide. [Two-row proof](../lean/TetraStereo/Combinatorics/FourLawPRows.lean)
4. One matching row suffices. [Three registered positions](../lean/TetraStereo/Combinatorics/FourLawPTriple.lean) recover a prime-length word up to translation. The matched steps account for the change of generator.

### Recheck the example by hand or in code

Use zero-based positions on a 31-site ring. Mark the following positions.

    0  2  3  4  5  6  7  10  12  16  19  20  24  25  27

For displacements 1 through 15, the autocorrelations and integer coefficients are

    C   −1  −1  −1    3   −5  −1  −1  −1   −1  −1    −5  −1  −1   3    −1
    B  −43  47  92  137 −118 −43 −88   2  152 −28  −163  47  17   2  −133

Set all other coefficients to zero and use C(−j) = C(j). The sum of B(j) C(jd) is 1800 at d = 1 and −1, and zero at the other 28 unit steps. Dividing by 1800 supplies S. The [integer certificate](../lean/TetraStereo/Combinatorics/FourLawPInteger.lean) and [exact computation](../lean/TetraStereo/Combinatorics/FourLawPExample.lean) use kernel reduction. The proof quantifies over all rival words without enumerating them. It establishes neither minimality of eight for this word nor W(31) ≤ 8.

## What the two independent stages cost

Write W(n) for the minimum order sufficient for **all** binary words of length n, and ω(n) for the number of distinct prime divisors. For prime p ≥ 7 the registered translation stage needs exactly three sites. Reflecting the set {0, 1, 3} preserves every two-site correlation but gives no translation. [Lower bound](../lean/TetraStereo/Combinatorics/FourLawPMirror.lean)

The second stage treats the step-indexed correlations as arbitrary rational channels on a cyclic group of size N = p−1. It asks for a common translation from all translated product sums through order b, allowing repetitions and mixed channels. In fact the following stage threshold holds for **any even cyclic order N ≥ 4**. Read the table from the top.

| Arithmetic condition on N | Exact b | Binary scanner upper bound for p ≥ 7 | Example p |
| --- | ---: | ---: | ---: |
| 3 divides N or ω(N) ≥ 3 | 6 | 18 | 19, 31, 71 |
| Otherwise, 4 divides N and ω(N) ≥ 2 | 5 | 16 | 41, 101 |
| All remaining cases | 4 | 12 | 17, 23, 47 |

[Arithmetic partition](../lean/TetraStereo/Combinatorics/FourLawPCases.lean) · [Exact channel threshold](../lean/TetraStereo/Combinatorics/FourLawPExact.lean) · [Prime scanner and optimal independent budget](../lean/TetraStereo/Combinatorics/FourLawPBudget.lean)

The independent budget is the least even integer at least 3b. Each of the two input guarantees is required to hold on its full stated domain. The binary scanner inherits the upper bound. A channel obstruction need not occur among the correlation arrays of binary words. The eight-site certificate uses this distinction.

**Why the cost changes.** An even multiple of a supported frequency can be reached using two factors when 3 is absent. A general multiple takes three. For orders with one odd prime factor other than three, compare the powers of two in the two character orders. Either the characters are nested or a shift reverses one sign and fixes the other. A [three-plus-two test](../lean/TetraStereo/Combinatorics/FourLawPAsym.lean) can then remove the residual sign using [that shift](../lean/TetraStereo/Combinatorics/FourLawPToggle.lean). When N is twice an odd prime power, [two plus two](../lean/TetraStereo/Combinatorics/FourLawPLift.lean) suffices. Pairwise consistent character equations admit one common shift on a cyclic group.

**Why fewer factors can fail.** An [antiperiodic signal](../lean/TetraStereo/Combinatorics/FourLawPAnti.lean) and its reflection can agree through order three. On a product with a four-cycle, a [two-channel example](../lean/TetraStereo/Combinatorics/FourLawPBlock.lean) hides a sign until two readings of one channel and three of the other coincide. With two independent odd coordinates, [each channel needs three](../lean/TetraStereo/Combinatorics/FourLawPDouble.lean). A separate [six-cycle](../lean/TetraStereo/Combinatorics/FourLawPSix.lean) and its reflection agree through degree five by a common second-order recurrence and 21 adjacent moments. Pullback along a quotient preserves both equality of measurements and the absence of a shift.

## Other consequences and limits

* [Every prime](../lean/TetraStereo/Combinatorics/FourLawPGlobal.lean) satisfies W(p) ≤ 18, including the small primes. The known W(11) = 6 puts the best uniform prime constant between 6 and 18. The exact value remains open here.
* [Odd n > 1](../lean/TetraStereo/Combinatorics/FourLawPBounds.lean) satisfy W(n) ≤ 12(ω(n)+1). Positive powers of two satisfy W(n) ≤ 32.
* [Every n > 1](../lean/TetraStereo/Combinatorics/FourLawPGlobal.lean) satisfies ω(n)/2 ≤ W(n) ≤ 45ω(n). The previous upper coefficient was 72. We retain the earlier bound 18(ω(n)+3) whenever it is tighter.

### Prior work and scope

Luke Pebody's [The Reconstructibility of Finite Abelian Groups](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/reconstructibility-of-finite-abelian-groups/AC34CE37E4EADC905C023A24E93C9951) addresses the multiset problem. [Pebody, Radcliffe and Scott](https://people.maths.ox.ac.uk/scott/Papers/plane.pdf#page=2) discuss the exact finite abelian classification and use a related two-stage reconstruction argument for the plane. The cyclic classification has substantial precedent. The Lean development gives explicit channel proofs, their cost under this scanner, and the separate word-dependent selector theorem. We make no priority claim. Whether the selector argument or these particular witnesses have appeared elsewhere requires further review.

The scanner is a mathematical model. These statements imply no chemical stability, experimental noise tolerance or physical readout mechanism.
