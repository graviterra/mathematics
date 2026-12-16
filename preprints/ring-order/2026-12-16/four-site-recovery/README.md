# Four-site measurements and exact recovery of binary rings

[**Download this proof**](reproduction.zip) · [Exact order and both companion studies](../)

[Lean results](../lean/TetraStereo/Combinatorics/FourResults.lean) · [Proof guide](PROOF.md) · [Verification and replay](REPLAY.md) · [Module list](evidence/modules.txt)

A ring carries one bit at each of its n positions. We want to know which repeating block produced it before some bits changed. The observer can count how often a pattern occurs, without keeping the positions or orientation of individual probes.

**The same four-site instrument succeeds for every allowed candidate set and error budget for which the complete damaged word could identify the block length.** There are also infinitely many rings where the full collection of third-order invariant measurements fails and fourth-order measurements succeed.

**Recovering a block label and recovering the entire ring have different limits.** Four sites suffice for every ring with at most four minority bits. With five minority bits there is an infinite family of collisions. On eleven sites the exact worst-case order is six. One counter gives 52 versus 68. [The eleven-site pair and its extensions](ELEVEN.md) explain why.

## The instrument

Choose offsets i, j, r. For each start a and each step d modulo n, look at the four bits at

    a,   a + i d,   a + j d,   a + r d.

Add one to the counter if an odd number of those bits are true. Output only the total. Every start and step contributes, including zero and noninvertible steps. Repeated positions are allowed and counted with multiplicity.

[FourCounter.lean](../lean/TetraStereo/Combinatorics/FourCounter.lean) implements this as `fourBits`. Its complete record has n³ indexed counts before removing redundancies. The order four describes the number of bits interacting in one sample. It makes no claim that four scalar readings suffice. The earlier four-tick result for the 210-site ring studies a different instrument.

## Exact criterion

Let C be any finite set of candidate block lengths at least two dividing n. The source may be any nonconstant binary block of a candidate length repeated around the ring. At most e bits may be changed adversarially. Every pair p < q in C must satisfy both conditions

    gcd(p, q) = 1
    2e < (n / (pq)) (p + q − 2).

These conditions are necessary and sufficient. The quotient in the second line is integral under the first condition. The label is the **supplied block length**. A nonconstant block may have a shorter fundamental period. If the labels share a divisor greater than one, even an undamaged word can have both labels. A problem requiring least periods for all composite labels would have different promises.

The executable reference decoder `answer C e` uses only the count record and public parameters. Its exhaustive search is expensive. The output for inconsistent or ambiguous inputs is unspecified by the guarantee. See [FourDecoder.lean](../lean/TetraStereo/Combinatorics/FourDecoder.lean).

## What the formalization establishes

| Question | Lean result | Scope |
| --- | --- | --- |
| When can the label be recovered? | [complete, criterion](../lean/TetraStereo/Combinatorics/FourResults.lean) | Exactly when the two pairwise conditions hold |
| Does it require cyclic arithmetic? | [optimal](../lean/TetraStereo/Combinatorics/FourSharp.lean) | The two-label result holds for arbitrary partitions into p < q groups whose intersections all have size h > 0. The strict bound is 2e < h(p + q − 2) |
| How small is the algebraic report? | [readout](../lean/TetraStereo/Combinatorics/FourReadout.lean), [order_four](../lean/TetraStereo/Combinatorics/FourOrder.lean) | Twelve exact scalar totals per pair suffice with direct access to the two partitions |
| What happens for labels 2, 3, 5, 7? | [four_exact, all_information](../lean/TetraStereo/Combinatorics/FourFamily.lean) | At n = 210m the sharp radius is 30m − 1 |
| Can order three match that radius? | [four_minimal](../lean/TetraStereo/Combinatorics/FourResults.lean) | At n = 1470m, m positive, all invariant measurements through order three fail for 204m ≤ e < 210m, where the order-four counter succeeds |
| What information do the scans preserve? | [equivalence](../lean/TetraStereo/Combinatorics/FourAverage.lean), [one_arity](../lean/TetraStereo/Combinatorics/FourParity.lean) | At every positive even order k, exact k-site parity counts are equivalent in distinguishing power to all invariant polynomial measurements through order k |
| When does one population determine another? | [support_bound](../lean/TetraStereo/Combinatorics/FourSupport.lean), [sparse_law](../lean/TetraStereo/Combinatorics/FourPopulation.lean), [tight_support](../lean/TetraStereo/Combinatorics/FourExtremal.lean) | A nonzero signed difference invisible through order k needs at least 2^k different configurations of each sign. Parity attains equality |
| Can we recover the entire observed ring? | [whole_word, whole_210, whole_1470](../lean/TetraStereo/Combinatorics/FourExamples.lean) | Every positive even k with 2^k > n φ(n) suffices. Orders 14 and 20 suffice for lengths 210 and 1470 respectively |
| Can a rare pattern lower the required order? | [local_recovery, same_order](../lean/TetraStereo/Combinatorics/FourLocal.lean) | A nonnegative order-t test active on just one distinct view suffices for whole-ring identification from order-t scans when t is even |
| Can four sites recover an entire ring? | [four_reconstruct](../lean/TetraStereo/Combinatorics/FourResults.lean) | Yes, for every length when one color occurs at most four times. The other ring need not be assumed sparse |

Here φ(n) is the number of invertible steps modulo n. Whole-ring reconstruction is up to translation, multiplication of the index by any unit modulo n, and optional global color reversal. This permits more index changes than rotation and reflection alone. It concerns the **observed word**. Error correction concerns its **original block label**.

## Interpretation

The measurement works because a common displacement preserves the relationship between sampled sites. Averaging over all displacements still permits recovery of averages over invertible ones. This provides a bridge from directly counted parity events to invariant polynomials, and from there to exact error correction and identification.

The work is mathematical. Physical realization, chemical interpretation, historical priority, optimal order for unrestricted whole-ring reconstruction, and the minimum number of scalar readings remain separate questions. No claim of computational efficiency follows from the order bound.
