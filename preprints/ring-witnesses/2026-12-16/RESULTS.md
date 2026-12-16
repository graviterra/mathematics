# What a ring can tell an observer

[Main result](README.md) · [Full import list](lean/TetraStereo/Combinatorics/LeapWitnessResults.lean) · [Reproduction](REPLAY.md)

## One clock for all prime questions

The clock in this section uses two walkers. The pooled experiment in the [three-count theorem](PROOF.md) uses one constant-velocity walker per launch. The two constructions address different questions.

Start at any pair of sites *a,b* with unlike signs. Write *d = b − a*. Both walkers begin at *a* with velocity *d*. At every tick they both move, then the second walker adds *2d* to its velocity. At tick *k* the two positions are

> a + kd &nbsp; and &nbsp; a + k²d.

Neither update takes a prime list or a requested subset as input. Translating or reversing the ring simply transforms the walks. More generally the [affine identity](lean/TetraStereo/Combinatorics/LeapReturnEdge.lean#L12) holds for all affine maps of the cyclic group. The cyclic displacement law, the initial states and synchronized updates are supplied by the model.

**Why prime periods appear.** An echo at time *k* means that every unlike launch reads its initial sign. These times are exactly the multiples of the word's least period. Order the return-time sets of nonconstant words by inclusion. The [maximal sets](lean/TetraStereo/Combinatorics/LeapReturnLaw.lean#L41) are precisely the sets of multiples of prime divisors of the ring length. Every such prime occurs. Maximality here is a comparison of schedules across possible words.

**How questions appear.** At a meeting from an adjacent pair, *n* divides *k(k−1)*. This condition also gives simultaneous meetings from every ordered unlike pair. Conversely, any nonconstant word has at least one contrasting edge, so simultaneous meetings imply the same divisibility condition. Consecutive integers are coprime. Each full prime power dividing *n* goes wholly to *k* or wholly to *k−1*. The Chinese remainder theorem gives [exactly one meeting](lean/TetraStereo/Combinatorics/LeapReturnUnique.lean#L34) per subset of distinct primes for 1 ≤ *k* ≤ *n*. For a ring of length 210 there are 16 such meetings.

At a meeting on a prime-period word of period *p*, the slow walker sees its first sign if *p* divides *k*, and the other sign otherwise. On the regular unit-pendant model this same single-edge test decides the [permitted cyclic exchange](lean/TetraStereo/Combinatorics/LeapReturnEdge.lean#L33) at that time, under the maximal-return hypothesis and *n* ≥ 3. The schedule enumerates questions. Assigning a specified name to a meeting can still require identifying its prime subset.

**What this loses.** For least period *r*, the global echo at a meeting holds precisely when the prime support of *r* is contained in the subset assigned to *k*. Consequently [all gate answers coincide](lean/TetraStereo/Combinatorics/LeapReturnSupport.lean#L35) for two words exactly when the prime supports of their periods coincide. Periods 2 and 4 cannot be separated this way on a ring divisible by 4. [Every meeting chooses a unanimous endpoint](lean/TetraStereo/Combinatorics/LeapReturnSupport.lean#L55) exactly for singleton support. This qualification matters. On the word 010000 the walk from 0 toward 1 at tick 3 returns to the first sign, even though shift 3 is forbidden.

## Individual site readings

The entries below identify a prime period on 210 registered sites. Incorrect replies are adversarial. There is no repeated site on a path in the supplied strategies.

| Incorrect replies | Fixed sites | Adaptive sites |
| ---: | ---: | ---: |
| 0 | 7 | 5 |
| 1 | 15 | 10 |
| 2 | 21 | 16 |
| 3 | 28 | 21 |
| 4 | 34 | 26 |
| 5 | 40 | 32 |
| 29 | 209 | — |

[Lean verifies the first five adaptive entries](lean/TetraStereo/Combinatorics/LeapAdaptiveExtended.lean#L30). The fifth-error strategy is a [separate tree certificate](adaptive/tree5.json) with 164,681 leaves. Its [replay](evidence/adaptive-sites.log) visits 2,106,979 reachable word and transcript pairs. To see why 31 readings fail, answer zero 29 times. There remains a period-5 single-residue pulse consistent with at most five lies, and also a period-7 pulse. Continue truthfully for the chosen period-5 pulse. Across seven competing period-7 pulses the first 29 answers cost 29 total mismatches. Two further answers can charge at most 12 more. Eliminating all seven would require 42, so 32 readings are necessary. The fifth-error upper bound is computational evidence.

* [Fixed readings and erasures](lean/TetraStereo/Combinatorics/LeapNoiseResults.lean#L46). With *t* errors and *e* known erasures, set *D = 2t + e + 1*. The [60-entry table](lean/TetraStereo/Combinatorics/LeapFixedCost.lean) gives the exact minimum over all decoders. Recovery is possible precisely when *D* ≤ 60. [The recurrence](lean/TetraStereo/Combinatorics/LeapFixedTable.lean#L34) adds 35 readings for five more errors when 3 ≤ *t* ≤ 24 and there are no erasures.
* [Noiseless feedback](lean/TetraStereo/Combinatorics/LeapFeedbackResults.lean#L63). For any finite set of at least two candidate prime divisors, the optimal depth equals the second-largest prime. After a reliable contrast, one site can implement an arbitrary binary question by simultaneous congruences. With *s* remaining possible primes, [the continuation fits in *k* steps](lean/TetraStereo/Combinatorics/LeapFeedbackContrast.lean#L138) exactly when *s* ≤ 2<sup>k</sup> in the stated prefix model.
* [Geometric interpretation](lean/TetraStereo/Combinatorics/LeapAdaptiveSpatial.lean#L26). Ten adaptive height-sign reports with at most one substitution determine every permitted cyclic exchange of the original registered 210-site placement.
* [Eventual law](lean/TetraStereo/Combinatorics/LeapEventResults.lean#L20). Fix at least three candidate primes, the largest two *p < q*. Allow the ring size to increase while its prime support stays fixed. The minimum fixed cost *M(D)* eventually satisfies *M(D+p+q−2) = M(D)+pq*, and the ratio tends to *pq/(p+q−2)*. Each observation contributes to exactly *p+q−2* of the *pq* singleton cuts. Choose a design of minimum integer slack in each residue class. Long blocks preserve the minimum slack for the top pair while every smaller pair has strictly better relative distance. The threshold is existential.

## Three other views of the same data

**A single sign total.** For an undamaged prime-period word with *W* positive signs, the [reduced denominator](lean/TetraStereo/Combinatorics/LeapReturnWeight.lean#L20) *n/gcd(n,W)* equals its period. For distinct prime divisors *p,q* the minimum separation between their possible weights is [exactly *n/(pq)*](lean/TetraStereo/Combinatorics/LeapReturnWeight.lean#L93). On 210 sites, weights 84 and 90 are attainable for periods 5 and 7. A weight-only decoder withstands two flips. Three flips can send either weight to 87.

**All pooled totals.** The [spectrum theorem](lean/TetraStereo/Combinatorics/UniversalRecoverSpectrum.lean#L50) says that the entire pooled time series is equivalent to Fourier energies summed over frequencies of equal additive order. The phase and the separate contributions within one order need not be determined. The new three-count result asks only for a promised prime label.

**Adaptive pooled totals.** A two-tick strategy could choose its second tick from the first answer. For [201 first ticks out of 210](evidence/feedback.log) there is a common first answer such that every possible follow-up still has an ambiguous pair. The [verifier](pairs/feedback.py) checks the common-answer requirement independently of the fixed-pair argument. The remaining first ticks are 5, 43, 65, 85, 95, 125, 127, 169 and 185. They form three arithmetic types, represented by 5, 43 and 85. This leaves the adaptive two-count question open.

## How the related capacity results fit

A prime witness in these results labels a distinguished reference pose. Counting witnesses does not count every point of the continuous space.

* [Boolean capacity](lean/TetraStereo/Combinatorics/LeapBoolResults.lean). Given *b* binary inputs, choose two distinct nonidentity shifts per input, all 2*b* shifts different. Count the primes that divide every selected shift and the ring size. For *b* ≥ 3, realizing every table of counts from zero to *d* requires and suffices to have *d*·2<sup>b−1</sup> distinct prime factors. The same threshold protects Boolean truth against deletion of fewer than *d* prime witnesses. The minimum period is the product of that many initial primes. This also holds at *b* = 2 for *d* ≥ 2. The remaining minimum periods are 12 for two inputs and one level, and three times the product of the first *d* primes for one input. Here *b,d* are positive.
* [Extremizers](lean/TetraStereo/Combinatorics/LeapBoolRank.lean#L164). For *b* ≥ 2, minimizing the number of distinct prime factors for one Boolean region with positive multiplicity *d* reaches the worst-case value precisely when the region contains an entire parity class and contains no full two-dimensional face. [The spatial bridge](lean/TetraStereo/Combinatorics/LeapWitnessBridge.lean#L19) supplies common-pose realizations.
* [Balanced cuts](lean/TetraStereo/Combinatorics/LeapCodeResults.lean). On 2*q* prime candidates, take one coordinate per complementary pair of balanced cuts. The full code has length binom(2q,q)/2 and constant distance binom(2q−2,q−1). The code and its optimum are classical. See [Lin, Moser and Chen, Corollary 46](https://arxiv.org/abs/1711.03310). The additional results describe how many rows an inclusion-minimal failure for *q* starting poses can lose before an entire cut disappears. Counting deficit from binom(2q,q), that threshold is 3 for *q* = 2 and 2*q* for *q* ≥ 3. See [the threshold proof](lean/TetraStereo/Combinatorics/LeapCodeThreshold.lean).
* [Cost under restrictions](lean/TetraStereo/Combinatorics/LeapCostProduct.lean#L39). If an impossible collection of *m* ≥ 2 shifts becomes possible after any one deletion, and all such surviving primes must lie in a prescribed infinite supply, the least ring size is the product of the first *m* allowed primes. The [threshold displacement result](lean/TetraStereo/Combinatorics/LeapWitnessBridge.lean#L76) connects this quantity to the analytic model under its complete-score expansion, enumeration and interior separation assumptions. No unconditional statement on the zeros of a zeta function follows.
