# Why ticks 1, 5 and 119 suffice

[Statement](README.md) · [Lean entry point](lean/TetraStereo/Combinatorics/LeapTrioResults.lean) · [Executable decoder](pairs/decode.py)

## Model and theorem

Let the sites be the integers modulo 210. A nonconstant Boolean block of prime length *p* in {2, 3, 5, 7} is repeated to fill the ring. Change at most 29 bits once, producing the observed word *v*. A launch from *a* toward *b* follows the two-position update

> (a, b) ↦ (b, 2b − a).

At tick *t* its position is *a + t(b − a)*. Count only launches with opposite starting signs. If *d = b − a*, the total at that tick is

> B(t) = Σ<sub>a,d</sub> [v(a) ≠ v(a+d)] [v(a) ≠ v(a+td)].

**Theorem.** Any two promised inputs with the same ordered triple (B(1), B(5), B(119)) have the same original prime period. The minimum number of fixed ticks is three. The first assertion is proved in [Lean](lean/TetraStereo/Combinatorics/LeapTrioResults.lean#L44). The lower bound uses [explicit counterexamples](pairs/witnesses.json).

Translation, reversal and simultaneous interchange of signs leave the totals unchanged. Complement both words in a source and observation pair if needed. This leaves the number of flips unchanged and ensures the observed weight *W* is at most 105. The original block now contains *k* ones, where 1 ≤ *k* < *p*. We still allow *k* to exceed half the block length.

## The shared arithmetic term

For each divisor *j* let *Mⱼ* be the sum of squared numbers of observed ones in the residue classes modulo *j*. Let *z* be the absolute difference between the numbers on even and odd sites. Define *S(t)* to count the disagreements between *a* and *a+td* over all ordered pairs *a,d*, with no condition on the first step.

Three elementary identities do the work.

1. For binary signs the product of two disagreement indicators with common base is half the sum of the two indicators minus half the disagreement of the endpoints. Sum this identity to get **2B(t) = S(1) + S(t) − S(t−1)**.
2. If *g* = gcd(210, *t*), each multiple of *g* occurs exactly *g* times as *td*. Counting within residue classes gives **S(t) = 2(210W − gM<sub>g</sub>)**.
3. The two parity counts sum to *W* and differ by *z*, so **2M₂ = W² + z²**.

It follows that

| Tick | Exact observation |
| ---: | --- |
| 1 | 2W(210 − W) |
| 5 | 210W + z² − 5M₅ |
| 119 | 210W + z² − 7M₇ |

Tick 119 is useful because gcd(210, 119) = 7 while gcd(210, 118) = 2. Tick 5 has the matching predecessor gcd. The first total fixes *W* on the normalized range. The other two share the same unknown parity term. [Formal identities](lean/TetraStereo/Combinatorics/LeapTrioParity.lean)

For competing explanations A and B, define Δ = z<sub>A</sub>² − z<sub>B</sub>². Equal observations force

> Δ = 5(M₅,A − M₅,B) = 7(M₇,A − M₇,B).

In particular Δ is a multiple of 35. Both imbalances have the parity of *W*. Even squares are 0 modulo 4, and odd squares are 1 modulo 8. Therefore Δ is a multiple of **140 at even weight and 280 at odd weight**. This constraint eliminates candidate explanations that would survive a separate real-valued estimate on each grouping.

## Constraints from 29 flips

Write *H* = 210*k* / *p* for the initial weight. A candidate requires |W − H| ≤ 29. At least *a* = ⌈(W + H − 29)/2⌉ original ones survive, and at most *b* = W − a ones are added.

**Own classes.** The *k* original positive classes contain at least *a* observed ones. Applying Cauchy–Schwarz separately to them and their complement gives the integer lower bound

> L<sub>p</sub> = ⌈((p − k)a² + kb²)/(k(p − k))⌉ ≤ M<sub>p</sub>.

The quadratic is increasing on the relevant side of the mean. The [proof](lean/TetraStereo/Combinatorics/LeapTrioBoundsOwn.lean) checks this condition for the feasible cases where the bound is used.

**Other classes.** For *j* a different candidate prime, each class modulo *j* initially contains exactly *r* = 210*k* / (*p j*) ones. This is the uniform Chinese remainder grid. If *cᵢ* denotes the final count and *bᵢ* the additions, then *cᵢ* ≤ *r + bᵢ* and *cᵢ* ≤ 210 / *j*. Summing the bounds on *cᵢ²* gives

> Mⱼ ≤ Uⱼ = r(W + b) + b min(b, 210/j − r).

For a period-3 pulse at W = 43, at most one one was added. At most one of the seven counts can be 11 and all the others are at most 10. Concentration gives at most 11² + 3·10² + 2² = 425. The [grid](lean/TetraStereo/Combinatorics/LeapTrioGrid.lean) only needs the weaker bound 437. [Cross bounds](lean/TetraStereo/Combinatorics/LeapTrioBoundsCross.lean) · [Packing](lean/TetraStereo/Combinatorics/LeapTrioBounds.lean)

**Parity.** A period-2 source has initial imbalance 105. All odd-period sources have initial imbalance zero. Each flip changes the signed difference by one. Thus the first case has *z* ≥ 76 and all the others have *z* ≤ 29.

## Reduction to one case

The following finite checks range over the indicated primes, all nonconstant block weights and 0 ≤ W ≤ 105. They use integer arithmetic and are checked by the Lean kernel. The [separation proof](lean/TetraStereo/Combinatorics/LeapTrioSeparation.lean) applies them to actual damaged words.

| Periods A and B | Reason for separation |
| --- | --- |
| 2 and any odd prime | 5U₅,A + 841 < W² + 76². Also 5M₅,B ≥ W². |
| 3 and *j* in {5, 7} | jUⱼ,A + 841 < jLⱼ,B, apart from the exception below. |
| 5 and 7 | 5L₅,A > 5U₅,B, so Δ > 0. Either the lower and upper bounds for Δ are inconsistent or its upper bound is strictly below the first positive multiple of 140 or 280, as appropriate. |

The exception has periods 3 and 7, one positive residue in each block, and W = 41. Here M₇,A ≤ 410 and M₇,B ≥ 508. Thus z<sub>B</sub>² − z<sub>A</sub>² ≥ 686. The only allowed multiple of 280 up to 841 is 840. The imbalances must be 1 and 29 respectively.

**The period-3 side.** All 29 flips are deletions from 70 ones. Each of the seven counts is at most ten and M₇,A ≥ 508 − 120 = 388. The only possible descending counts are (10, 10, 10, 10, 1, 0, 0). Indeed the best alternative is (10, 10, 10, 9, 2, 0, 0), with square sum 385. Each of the four full classes contributes exactly two sites in each class modulo 5. One further site gives counts (9, 8, 8, 8, 8), hence **M₅,A = 337**. [Lean proof](lean/TetraStereo/Combinatorics/LeapTrioThree.lean)

**The period-7 side.** The parity totals are 35 and 6. Starting from 15 and 15 uses the full budget of 20 additions and 9 deletions. All 15 original ones of the majority parity survive. Three lie in each residue modulo 5. The common observations would require **M₅,B = 337 + 840/5 = 505**. Five integers of at least three summing to 41 cannot have square sum 505. The [final lemma](lean/TetraStereo/Combinatorics/LeapTrioSeven.lean) verifies this by a bounded recurrence over nondecreasing counts. This rules out the last overlap.

## Why two fixed ticks fail

A tick depends only on its residue modulo 210. For each of 104 pairs, [the data](pairs/witnesses.json) give two triples of the form `[p,k,flipped_sites]`. Before the flips a site is positive exactly when its residue modulo *p* is below *k*. The [verifier](pairs/verify.py) checks the distance budget and distinct prime labels. It evaluates all 210 totals for each word using the defining two disagreement indicators. For each witness it marks every pair of ticks on which both answers agree. The union covers all 210·211/2 = 22,155 unordered pairs with repetition. For any fixed pair, at least one witness defeats every possible decoder.

This lower bound concerns fixed ticks. If the second tick depends on the first answer, all proposed counterexamples for a given first tick must also agree on the **same first answer**. The fixed-pair certificate alone does not give that stronger conclusion.
