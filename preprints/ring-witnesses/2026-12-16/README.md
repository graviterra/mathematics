# Three counts recover the prime period of a damaged ring

**Graviterra Mathematics · 16 December 2026**

Imagine 210 sites around a ring, each pointing up or down. The signs originally repeated every 2, 3, 5 or 7 positions. Someone flips as many as 29 signs. Even if no rotational symmetry survives, three exact totals identify the original period.

[Proof of sufficiency](lean/TetraStereo/Combinatorics/LeapTrioResults.lean#L44) · [Two-count counterexamples](pairs/) · [Research note](PROOF.md) · [Other theorems](RESULTS.md) · [Reproduce the results](REPLAY.md) · [Download](reproduction.zip)

## What is counted?

Launch one probe for each **ordered pair** of opposite signs. The first site is its starting point. The second tells it how far to advance on every tick. At tick *t*, count the probes that see a sign different from the one at their starting point. Call the count *B(t)*. No site labels or probe identities appear in the three numbers passed to the decoder.

| Damaged example | B(1) | B(5) | B(119) | Original period |
| --- | ---: | ---: | ---: | ---: |
| A | 12,250 | 4,206 | 4,572 | 5 |
| B | 11,682 | 4,206 | 4,572 | 7 |

Each example differs from its original pattern at 29 sites. The last two columns of measurements agree exactly. The first count breaks the tie. The complete inputs appear in [witness pair 104](pairs/witnesses.json).

## The threshold

| Claim | Evidence |
| --- | --- |
| Ticks 1, 5 and 119 always suffice at 29 flips | Lean [three_exact](lean/TetraStereo/Combinatorics/LeapTrioResults.lean#L44) and [decoder](lean/TetraStereo/Combinatorics/LeapTrioResults.lean#L59) |
| No two predetermined ticks suffice | 104 explicit pairs of damaged words collectively defeat all 22,155 choices, including repeats. A [standalone verifier](pairs/verify.py) evaluates the launch rule. |
| At 30 flips even the full damaged ring can be ambiguous | Lean [impossible_30](lean/TetraStereo/Combinatorics/UniversalRecoverPooled.lean#L87) |

Thus the exact minimum for **fixed pooled readings** is three. This improves the [four-count decoder](lean/TetraStereo/Combinatorics/UniversalRecoverPooled.lean#L75) at the same error radius. The Lean proofs cover sufficiency and the 30-flip obstruction. The two-tick lower bound is a separate finite certificate.

The key is the common parity contribution at the two odd ticks. A possible change in this contribution must be consistent with both five-way and seven-way groupings of the same damaged word. The divisibility and error bounds leave a single exceptional case. It would require five integers of at least three with sum 41 and square sum 505. There is no such tuple. [Read the argument](PROOF.md).

## A second question about the clock

Can a ring produce the questions that distinguish its prime periods without receiving a list of primes? Two walkers with a shared start can do this in the cyclic model. In one revolution their meetings present every subset of the ring's distinct prime factors exactly once. Two different periods give identical answers throughout those meetings precisely when they have the same prime factors. The clock sees the shared prime support and loses the exponents. [Construction and limitations](RESULTS.md#one-clock-for-all-prime-questions)

## Scope

The flips occur once, before launch. The measurements are exact integer totals over many launches. The promise concerns nonconstant binary prime-period sources and the target is the original period. The decoder need not recover the original placement, the repeating block or the flipped sites. Three totals do not mean three individual pendant readings. [Fixed and adaptive site readings](RESULTS.md#individual-site-readings) have different costs.

The model does not establish a physical measurement process, chemical stability or a general nomenclature rule. Independent expert review and historical priority remain open. The [replay guide](REPLAY.md) distinguishes Lean, the finite certificate and the illustrative executable decoder.

## Citation

Graviterra (2026, December 16). *Three counts recover the prime period of a damaged ring*. Graviterra Mathematics, research with ChatGPT. Cite the repository revision and relevant theorem or certificate. The release incorporates the TetraStereo prime-memory work and the supplied fixed and adaptive recovery studies. See the repository [citation and licensing guide](../../../CITATION.md).
