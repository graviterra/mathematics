# A proof guide to four-site recovery

All theorem names below belong to `TetraStereo.Four`. The entry point is [FourResults.lean](../lean/TetraStereo/Combinatorics/FourResults.lean). The argument has two parts. First we separate damaged blocks using a small set of explicit polynomials. Then we prove that the observed parity counts suffice to evaluate their distinctions. The second argument applies to every order and also gives whole-word reconstruction.

## 1. An anonymous report for two partitions

Let two partitions have p and q classes with 2 ≤ p < q, and exactly h sites in every intersection. Divide the number of positive bits in each intersection by h. This produces a p by q matrix Z with entries in [0,1]. Sources that depend on the first partition fill a nonempty proper set K of rows. Sources that depend on the second fill a nonempty proper set of columns.

Write Rᵢ for a row total, W for the sum of all entries and E = (p + q − 2)/2. The normalized number of errors relative to K is exactly

    W + |K|q − 2 Σᵢ∈K Rᵢ.

The proof [loss_eq](../lean/TetraStereo/Combinatorics/FourPanel.lean) bridges Hamming errors and this real-valued formula. The geometric argument applies to all fractional matrices in the unit box.

The report uses the following row quantities and their indicated column counterparts.

    H = Σ Rᵢ²
    C = Σ Rᵢ³
    Sᵢ = Rᵢ² − Σⱼ Zᵢⱼ²
    D = Σ Rᵢ Sᵢ
    N = Σ Rᵢ² Sᵢ

The quantity Sᵢ counts products across different cells in a row. Let Z' = 1 − Z, with W' its total. Store the square of W − W', the sum H(Z) + H(Z'), and two numbers for each of C, D, N and the column versions of D and N.

    F(Z) + F(Z')
    (W − W') (F(Z) − F(Z'))

These twelve totals survive arbitrary permutations of rows, columns and sites within cells, as well as global color reversal. The apparent fifth-order expression for N has degree at most four because the degree-four parts in its difference cancel. [FourOrder](../lean/TetraStereo/Combinatorics/FourOrder.lean) tracks that cancellation in a grammar of sums, differences and products of site readings. [FourSymmetry](../lean/TetraStereo/Combinatorics/FourSymmetry.lean) proves the relabeling result.

## 2. Why equal reports cannot straddle the decision boundary

Suppose X is within distance E of a set of K rows and Y within distance E of a set of L columns, both strictly. Equal reports let us align their masses W by possibly complementing Y. We can complement both matrices to arrange 2|K| ≤ p, breaking a tie using |L|. The row energies must now agree.

For p ≥ 4, put k = |K| and l = |L|. Outside the case k = l = 1, the bounds in [FourEnergy](../lean/TetraStereo/Combinatorics/FourEnergy.lean) and [FourMargin](../lean/TetraStereo/Combinatorics/FourMargin.lean) give

    a = (W + kq − E)/2
    b = (W − lp + E)/2
    H(Y) < lW + (l+b)b ≤ a²/k + (W−a)²/(p−k) ≤ H(X).

When k = l = 1 a different statistic is needed. Define the level N/D with Lean's value zero at a zero denominator. Define the score of Z at t as (t−1)(t−level(Z)). Set A = (W+q−E)/2 and B = (W+p−E)/2, so A+B = W+1. The occupied row in X has total strictly above A. [pulse_strict](../lean/TetraStereo/Combinatorics/FourPulse.lean) forces the row score at A below the column score at B. Applying the same argument to the transpose of Y forces the reverse inequality. Equal reports and the nonbalanced mass in this case identify the scores, a contradiction. [FourSmall](../lean/TetraStereo/Combinatorics/FourSmall.lean) handles p = 2 and p = 3 separately.

Together these prove [separation](../lean/TetraStereo/Combinatorics/FourSeparation.lean). For sharpness, one row and one column differ in exactly h(p+q−2) bits. Once twice the error budget reaches this number, an intermediate word lies in both error balls. Even full registered access cannot distinguish the two explanations.

## 3. From arbitrary partitions to one ring

For coprime divisors p and q of n, residues modulo p and q give partitions with exactly n/(pq) sites in each intersection. Pairwise separation determines the supplied label. If two labels share a divisor d > 1, the word positive exactly on multiples of d fits both sources without any error. This proves the necessity of coprimality for these promises.

See [FourCycle](../lean/TetraStereo/Combinatorics/FourCycle.lean) and [FourUniversal](../lean/TetraStereo/Combinatorics/FourUniversal.lean). The direct report per pair is useful when the partitions themselves can be addressed. The following argument justifies the fixed instrument whose offsets are chosen independently of the candidate labels.

## 4. Why the measured counts suffice

Encode each bit by a sign. A product of signs has sum n² minus twice the number of negative outcomes over all starts and steps. Repeating an offset twice leaves the product unchanged. Translating all offsets can make the first one zero. Thus all even products through a positive even order k are obtained using one fixed arity.

Any polynomial test of degree at most k expands into a linear combination of products of at most k signs. Averaging the test with its color reverse kills the odd products. To see why the noninvertible steps do not spoil the information, compare two words with the same record. Let F(d) be the difference of their color-symmetrized test sums over starts at step d. Scaling the offsets by r gives

    Σ_d F(rd) = 0    for every r.

For each divisor g of n the map d ↦ gd hits every multiple of g exactly g times. Hence the sum over those multiples vanishes. Intersections of two such sets correspond to the least common multiple. Removing the union of all proper nonunit classes leaves a zero sum over the units. The proof [sieve](../lean/TetraStereo/Combinatorics/FourSieve.lean) implements the removal by finite induction.

On invertible steps an invariant test is constant over each word's views. Therefore equal records imply equality of every invariant polynomial through order k. Conversely, each even scan is itself such an invariant polynomial. This is [equivalence](../lean/TetraStereo/Combinatorics/FourAverage.lean). In particular every component in the twelve-total report qualifies. Equality of count records implies equality of those reports.

Every color-blind odd order adds zero distinguishing power to the preceding even order. [three_exact](../lean/TetraStereo/Combinatorics/FourThreshold.lean) identifies the entire third-order record with the earlier return history. The existing [collision construction](../lean/TetraStereo/Combinatorics/UniversalRecoverCollisionFull.lean) supplies two damaged words with underlying labels 5 and 7. Their equal histories persist under repetition. The four-site upper bound and the third-order obstruction meet on the error interval given in the [results](../lean/TetraStereo/Combinatorics/FourResults.lean).

## 5. Population size and the cost of ambiguity

Take a signed population δ on binary configurations that gives zero against every polynomial through degree k. If δ is nonzero, the constant test implies both signs occur. Pick configurations of opposite signs and a bit where they differ. Restricting to either value of that bit leaves a nonzero population invisible through order k−1, because the selector for that bit is linear. Induction gives at least 2^k distinct configurations of each sign. On k+1 bits, parity achieves equality by canceling every product that omits a bit.

Consequently if one nonnegative population has fewer than 2^k distinct configurations, no other nonnegative population with the same order-k moments can differ from it. This is a one-sided bound. A competing population may be arbitrarily large.

Apply this to the multiset of views of a ring, generated by n starts, φ(n) units and two color choices. The unit-sum argument recovers their joint polynomial moments. At even k these moments also determine order k+1. Thus a sufficient condition to identify the observed ring up to the three symmetries is

    2n φ(n) < 2^(k+1).

The bound is sharp for general signed populations. This proof does not establish optimality for ring orbits. The number of addresses may still be very large.

## 6. An observation can supply its own reference

Multiply the mass at every view by a nonnegative test f of order t. If f is positive on at least one but fewer than 2^l distinct views, moments through order t+l determine this weighted population. Any common view identifies the ring up to symmetry. When t is even and exactly one view survives, the last order comes for free. This is [same_order](../lean/TetraStereo/Combinatorics/FourLocal.lean).

There is a second way to exploit this. Order two determines the weight W up to its complement n−W. To isolate a particular word inside the weight-W layer, multiply the raw bits at its positive sites. If W ≤ k, this has order at most k and isolates that word inside the layer. When the layers are distinct, a linear factor vanishing at n−W removes the other layer. When they coincide no factor is needed. At even k the possible extra order again comes for free. Complementing the input covers either minority color.

[FourSparse](../lean/TetraStereo/Combinatorics/FourSparse.lean) proves this for all positive even k. The conclusion concerns the full parity record and all possible competitors. It does not require knowing the sparse sites before collecting the data.
