# When decay turns into growth on prime binary rings

[**Download the 490-module proof archive**](reproduction.zip) · [Binary ring study](../)

[Lean results](../lean/TetraStereo/Combinatorics/FourLawXResults.lean) · [Exact 29-site check](TURN.md) · [Verification](REPLAY.md)

**The unrestricted six-site theorem remains open.** For two families below the return must eventually increase forever and the six-site table identifies the ring. An exact finite example shows that the first positive increment can precede recovery of the initial value by a full step.

| Ring or condition | Conclusion |
|---|---|
| Marked sites off one center form a single translated multiplicative coset, with either bit at the center | Amplification and six-site identification at every prime |
| More than one quarter of the nonzero rescalings about a single center preserve the word | Amplification and six-site identification at every prime |
| All marked origins without a nonidentity symmetry give one class up to rescaling, 4 ≤ k < p | Strict growth begins before p(m+1) whenever p < 2^m |
| Full quadratic rank on one color | An exact exponential contribution to the return at every tick |
| 29-site ring marking 0, 1, 2, 3, 4, 5, 6 and 8 | The minimum occurs at tick one. The initial value is exceeded at tick three. The enclosure inputs are checked outside Lean. |

## Observations and recovery

A word assigns one of two colors to each site modulo the prime p. A reading counts odd parity over all starts and all steps for a list of six offsets beginning with zero. The step zero and repeated offsets are included. The observable is the complete table. Equivalence allows translation, rescaling by a nonzero residue and swapping the colors. A proof for six-site readings can use many entries of the table.

For one choice of the marked color let B consist of distinct presentations z(i) = x(a+id) with x(a) marked and d nonzero. Let k be the number of marks. A quadratic test f is a polynomial of degree at most two in the site bits. For target b let d(b,z) be the number of marks of b missing from z. Write

    S_b(f) = Σ_{z in B} (1−d(b,z)) f(z)².

Only the target contributes positively. The earlier [transfer theorem](../lean/TetraStereo/Combinatorics/FourLawVWeighted.lean) gives recovery when this score is positive. The score has degree at most five and requiring the root to be marked costs the sixth site.

The return is a mathematical diagnostic computed from a source word. Project onto the space of quadratic tests on B using the orthogonal projector P. For each target b start at its row P_b. One tick multiplies each component z by 1+(1−d(b,z))/p, then projects back. Let R(j) be the sum of the squared row norms at tick j. Let J(j) add the returns in both colors. J(0) is the sum of the two ranks. The earlier [dichotomy](../lean/TetraStereo/Combinatorics/FourLawWResults.lean) proves that one strict increase forces permanent growth and identifies the ring. A nonincreasing J means this particular decoder fails. A collision would additionally require an inequivalent word with the same table.

## Almost every origin permits exact selection of the step

For marked set A test each possible starting site a by two sums in the prime field.

    M₁(a) = Σ_{i in A} (i−a)
    M₂(a) = Σ_{i in A} (i−a)²

For a nonconstant ring the leading coefficients are −k and k, both nonzero. Thus the first sum vanishes at at most one site and the second at at most two. There are [at most three exceptional sites](../lean/TetraStereo/Combinatorics/FourLawXOrigins.lean) in total. A zero means the test is inconclusive.

At an origin where both sums are nonzero, list the nonzero sites in powers of a generator g. Let F be the integer polynomial whose coefficients are these marked bits. The two sums are F(g) and F(g²) in the prime field. If F vanished at a primitive complex root of order p−1 or (p−1)/2, its cyclotomic divisor would force the corresponding modular value to vanish too. This [reduction](../lean/TetraStereo/Combinatorics/FourLawXResidue.lean) guarantees two families of [nonzero Fourier components](../lean/TetraStereo/Combinatorics/FourLawXModes.lean) of the rooted word.

Every exponent modulo p−1 is a sum u+v or u+2v with u,v units modulo p−1 by the [arithmetic splitting lemma](../lean/TetraStereo/Combinatorics/FourLawXSplit.lean). Products of two suitably normalized components therefore realize every frequency of a step change. Summing the frequencies and taking real parts constructs a [quadratic test](../lean/TetraStereo/Combinatorics/FourLawXIsolate.lean) nonzero at the selected step and zero at every other nonzero step at this origin. Each term uses a component of full order. This also forces the test to vanish on any word invariant under a nonidentity rescaling about its root.

The unresolved issue is the choice of origin. Other marked starting sites can give distinct families of presentations that the same test still sees.

## Which rings cannot stall

If all marked origins without a nonidentity symmetry are equivalent under step changes, a good one selects a single target among the entire set B. This proves the [one-class theorem](../lean/TetraStereo/Combinatorics/FourLawXClass.lean). For a [coset](../lean/TetraStereo/Combinatorics/FourLawXCoset.lean), the marked sites away from the center have the form c+rH for a multiplicative subgroup H. The center may also be marked. The subgroup acts transitively off the center on these marks. The center itself admits a nonidentity symmetry in the range k ≥ 4. Small and constant cases are handled in the [recovery proof](../lean/TetraStereo/Combinatorics/FourLawXRecovery.lean).

For a different test, count h nonzero factors d that preserve the entire word by i ↦ c+d(i−c). If growth fails, each color needs two inequivalent marked origins without rooted symmetry. For h > 1 these sites lie away from c. Each sweeps out h distinct sites, and the two sets are disjoint. The other color needs another two disjoint sets. Thus [4h ≤ p−1](../lean/TetraStereo/Combinatorics/FourLawXFour.lean) for any stalled ring. The case h = 1 follows from coverage through length thirteen. The contrapositive gives a direct test at any one center.

More precisely, at **every** good marked origin in a stalled ring, any selecting quadratic must satisfy

    f(b)² ≤ Σ_{z in C} (d(b,z)−1) f(z)²,

where C keeps only different classes with no rooted symmetry and at least two missing marks. The [competition theorem](../lean/TetraStereo/Combinatorics/FourLawXCompetition.lean) proves that C must be nonempty. The [boundary theorem](../lean/TetraStereo/Combinatorics/FourLawXResults.lean) applies this restriction to both colors of both words in any actual six-site collision. Ruling out such competition simultaneously in both colors remains open.

## What forces reversal

A positive score fraction c = S_b(f) / Σ f(z)² forces

    J(j) ≥ c (1+c/p)^(2j).

This [growth estimate](../lean/TetraStereo/Combinatorics/FourLawXGrowth.lean) works even when the score comes from a test other than the initial projection row. Exact isolation gives c = 1. The initial value is at most 2p², and (1+1/p)^p ≥ 2. Thus at time p(m+1) with p < 2^m, J has already passed its initial value. The [deadline proof](../lean/TetraStereo/Combinatorics/FourLawXDeadline.lean) obtains a strict increase before that time and all subsequent increments are positive.

There is also a [rank bound](../lean/TetraStereo/Combinatorics/FourLawXForecast.lean). Let r be the quadratic rank, N the number of distinct rooted presentations and C = (k−1)(p−k)/(p−1). For r > 0 put c = 1−C(N−r)/r. The theorem allows any real tuning parameter in the spread formula. This choice uses (k−1)/(p−1). Provided 1+c/p ≥ 0, the one-color return satisfies

    r (1+c/p)^(2j) ≤ R(j) ≤ r (1+1/p)^(2j).

The [upper bound](../lean/TetraStereo/Combinatorics/FourLawXCeiling.lean) follows from the contraction of projection and a bound on every multiplier. When r = N both sides coincide. This gives the entire one-color return from a single rank.

Finally, a decaying contribution has a universal limit on how fast it can fall. For j ≥ 1 the [loss bound](../lean/TetraStereo/Combinatorics/FourLawXBrake.lean) is

    R(j) − R(j+1) ≤ r j^j / (j+1)^(j+1).

The proof telescopes the inequality R(i+2) ≥ 2a R(i+1) − a² R(i) at a = j/(j+1). As soon as the gain from a full-rank color exceeds this limit for the other color, growth is permanent. For the 29-site ranks alone this guarantees a positive increment from tick six onward. The [finite calculation](TURN.md) sharpens that to tick one.
