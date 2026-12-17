# Which binary rings can select their own pair of directions?

[**Download the 392-module proof**](reproduction.zip) · [Lean results](../lean/TetraStereo/Combinatorics/FourLawQResults.lean) · [Exact count](../lean/TetraStereo/Combinatorics/FourLawQCensus.lean) · [Proof replay](REPLAY.md)

**Six sites per reading suffice at every safe prime, and the bound is sharp over that family.** A safe prime is a prime p for which q = (p − 1)/2 is prime. The proof explains what the scanner does when it cannot pick out a direction. At safe primes p ≥ 7, the failure itself forces a symmetry of the original word.

Imagine an observer who can query patterns of offsets on a binary ring. The observer gets an odd-parity count pooled over every starting point and every modular step, including zero. Two words count as the same if they differ by a translation, an invertible rescaling, a global exchange of the colors or a combination of these. W(n) denotes the smallest measurement order that distinguishes all other pairs at length n. Order six allows the whole table of six-offset readings. Six limits how many offsets enter each reading. The table can contain many readings.

## The exception has a center

Take a safe prime p ≥ 7. A word fails the selector test exactly when some site c satisfies

    x(c + 4i) = x(c + i)    for every i modulo p.

This is a spatial test involving a single dilation. It is equivalent to the apparently weaker condition that every nonzero displacement has the same pair count. [Dilation theorem](../lean/TetraStereo/Combinatorics/FourLawQDilation.lean#L51) · [Flat pair theorem](../lean/TetraStereo/Combinatorics/FourLawQFlat.lean#L79)

Multiplication by 4 has two nonzero orbits, the squares and the nonsquares. The word can freely choose one color for the center and one for each orbit. If two distinct centers work, composing the corresponding symmetries gives a nonzero translation. At prime length that makes the word constant. Each center therefore yields six distinct nonconstant exceptions, and the two constants occur at every center. [Three binary choices in Lean](../lean/TetraStereo/Combinatorics/FourLawQPatterns.lean#L53) · [Center uniqueness](../lean/TetraStereo/Combinatorics/FourLawQDecode.lean#L48)

**Exactly 6p + 2 of the 2ᵖ labeled words fail.** This count precedes identification under the symmetries. It includes all binary assignments of the three bits. [Count theorem](../lean/TetraStereo/Combinatorics/FourLawQCensus.lean#L27)

| Length | All labeled words | Failures | Six-site recovery |
| ---: | ---: | ---: | --- |
| 7 | 128 | 44 | All words |
| 11 | 2,048 | 68 | All words |
| 23 | 8,388,608 | 140 | All words |
| 47 | 140,737,488,355,328 | 284 | All words |

At length 11, mark the nonzero squares 1, 3, 4, 5 and 9. Dilation by 4 permutes these five sites and also permutes the other five nonzero sites. Moving the center translates the pattern. The small safe prime 5 is covered by the six-site bound and the flat pair theorem. The dilation criterion and count above require p ≥ 7.

## The law at every length

Write the two colors as signs, and let C(j) be the sum over sites i of the product of the signs at i and i + j. A two-step selector is an affine combination

    S(d) = c + Σⱼ bⱼ C(jd)

that equals one at exactly two invertible steps d and zero at all the others. For n ≥ 3 the two steps must be opposites, since C(j) = C(−j). The coefficients may depend on the reference word. [Definition](../lean/TetraStereo/Combinatorics/FourLawPSelect.lean)

Let χ be a multiplicative character on the invertible steps. It is even if χ(−1) = 1. Call a nontrivial even character blind if

    Σ_d χ(d) C(jd) = 0    for every offset j.

**For every positive n, a selector fails exactly when n ≤ 2 or a blind character exists.** At prime length it suffices to test j = 1. At composite lengths the different offset orbits matter. [General theorem](../lean/TetraStereo/Combinatorics/FourLawQLaw.lean#L39) · [Prime test](../lean/TetraStereo/Combinatorics/FourLawQPrime.lean#L40)

The stronger [synthesis theorem](../lean/TetraStereo/Combinatorics/FourLawQMissing.lean#L20) describes the whole space of responses. Rescaling the argument of one available column gives another available column. Fourier averaging its translates therefore isolates each character that occurs in it. Constants supply the trivial character. Conversely every missing nontrivial character vanishes on the entire span. The target indicator of opposite steps has a nonzero coefficient at every even character. Fourier inversion and taking real parts finish the test.

## Why six sites suffice when the selector works

First align the color counts of the two words. An odd prime has no exact tie between the colors. Equal six-site records then force equality of the invariant step sums used below.

1. The same selector coefficients applied to a rival give a response with sum of squares two. Each value occurs at least twice because of reversal. Every value is therefore at most one in absolute value.
2. The step sum of S²(1 − S) is zero on the reference and has degree at most six in the signs. On the rival every summand is nonnegative, so every value is zero or one. Exactly two steps survive. [Selector transfer](../lean/TetraStereo/Combinatorics/FourLawQTransfer.lean)
3. Multiplying the selector by a correlation through triples costs at most five sites. The measured sum gives that correlation pooled over the two opposite steps. At an odd prime, these pooled correlations determine a rational signal up to translation and reflection. [Six-site theorem](../lean/TetraStereo/Combinatorics/FourLawQSix.lean#L34)

The last assertion has a separate [Fourier proof](../lean/TetraStereo/Combinatorics/FourLawQDihedral.lean#L39). Write A(s) for a Fourier coefficient and consider B(s) = A(s)² A(−2s). The pooled triple gives the sum of B(s) and B(−s). Power data give their product. Thus the unordered pair is determined. One live frequency chooses an orientation, and rational Galois conjugacy propagates that choice. The ratio between corresponding coefficients squares under doubling. Iteration gives an odd-order root of unity. [Cyclotomic descent](../lean/TetraStereo/Combinatorics/FourLawQRoot.lean) reduces it to a p-th root, giving a translation. The proof treats the constant signal separately.

## Why failure also suffices at safe primes

At a safe prime the group of steps modulo reversal has prime order q. Its nontrivial characters form a single rational Galois orbit. One missing even mode therefore kills every nonconstant mode of the pair profile. In incidence coordinates, the marked set has constant off-zero intersection size λ with its translates. This connects the scanner to the multiplier theory of cyclic difference sets.

Here is the mechanism in the [group algebra proof](../lean/TetraStereo/Combinatorics/FourLawQComposeRing.lean). Let D be the incidence vector, J the all-ones vector, h the zero-offset intersection minus λ and Dᵘ the rescaling by u. Multiplication below is cyclic convolution. Define the centered overlap E(u) by

    E(u) = Dᵘ D⁻¹ − λJ
    E(u) E(v)ᵘ = h E(uv).

Here D⁻¹ denotes reflection of the indices. For h positive, every prime divisor r of h lies strictly between 1 and p − 1, since 2h ≤ p. Its class generates the group of directions modulo reversal. Every square step is therefore a power of r modulo p. Reduction modulo r turns the corresponding rescaling into a Frobenius power. The composition identity with v = u forces all the square-step overlaps to vanish modulo r. Dividing the whole family together preserves the identity with a smaller h, including when r occurs repeatedly. [Frobenius](../lean/TetraStereo/Combinatorics/FourLawQFrob.lean) · [Repeated division](../lean/TetraStereo/Combinatorics/FourLawQDivide.lean) · [Residue condition](../lean/TetraStereo/Combinatorics/FourLawQPowers.lean)

The centered coefficients sum to h. Divisibility forces some coefficient to be at least h. At that displacement a sum of squared differences is zero. Consequently every square rescaling is a translate. The zero case follows directly from the sum and the norm comparison. [Matching theorem](../lean/TetraStereo/Combinatorics/FourLawQPeak.lean#L55)

For p ≥ 7 this gives the centered dilation above. Every step is a power of 4 up to sign. All reflection-pooled rows of the reference therefore agree. The sum of squared deviations of a rival's pooled triples from that common value costs six sites. It vanishes, forcing the same row everywhere. The reflection theorem finishes recovery. [Safe-prime proof](../lean/TetraStereo/Combinatorics/FourLawQConstant.lean#L44)

## Sharpness and the remaining prime problem

The marked sets {0,1,2,3,6} and {0,1,2,3,7} at length 11 agree through order five and represent different words under the allowed identifications. The six offsets 0,1,2,3,5,6 give counts 52 and 68. Both words have selectors. Hence six is the least uniform bound both for selectable words at odd primes and for all words at safe primes. Individual lengths may need less. [Selector certificates](../lean/TetraStereo/Combinatorics/FourLawQSharp.lean#L36) · [Counts](../lean/TetraStereo/Combinatorics/FourSix.lean) · [Uniform optimum](../lean/TetraStereo/Combinatorics/FourLawQConstant.lean#L62)

At primes congruent to 3 modulo 4, pooling reversals first gives **W(p) ≤ 12**. For even m = (p − 1)/2 ≥ 4 the same construction gives the least even integer at least three times the [rational channel threshold](../lean/TetraStereo/Combinatorics/FourLawPCases.lean) at m. The global bracket remains **6 to 18**. At length 31 the independent strategy needs a budget of 18, the pooled proof gives 12 for all words, and the specified example needs at most six. [Bounds](../lean/TetraStereo/Combinatorics/FourLawQCompose.lean#L50) · [31-site comparison](../lean/TetraStereo/Combinatorics/FourLawQResults.lean#L16)

The [exact remaining criterion](../lean/TetraStereo/Combinatorics/FourLawQBoundary.lean#L20) restricts any six-site failure to p ≥ 17 with composite (p − 1)/2. After aligning the colors, the two words must tie in the six-site table and share exactly the same nonempty set of blind characters.

* For each nontrivial even character active in the step-indexed correlations through triples, take a single nonzero channel. Always use the pair channel when it is live. The [common zeros](../lean/TetraStereo/Combinatorics/FourLawQShared.lean#L34) and mixed products ensure the ratio of the two coefficients then fixes the phase for every channel at that frequency.
* Keep one representative per orbit under powers coprime to p − 1. Ask whether the ratio is χ(a) for a common invertible step a. The same a must work for all retained frequencies. [Channel choice](../lean/TetraStereo/Combinatorics/FourLawQRequests.lean#L37)
* In this cyclic group a simultaneous solution exists exactly when each subsystem of at most two equations has a solution. Thus a single impossible phase or a conflicting pair witnesses inequivalence **among six-site ties**. [Two-equation theorem](../lean/TetraStereo/Combinatorics/FourLawQOrbitTest.lean#L55)

The equations use the candidate words. They constrain the search for a counterexample and do not provide a two-reading scanner. Whether binary words can realize such an incompatible system while tying at order six remains open here.

## Context and verification

For the translation problem see Radcliffe and Scott, [Reconstructing subsets of Zn](https://people.maths.ox.ac.uk/scott/Papers/reconzn.pdf), and Pebody, [The Reconstructibility of Finite Abelian Groups](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/reconstructibility-of-finite-abelian-groups/AC34CE37E4EADC905C023A24E93C9951). The difference-set argument belongs to the classical multiplier tradition. See Turyn, [The Multiplier Theorem for Difference Sets](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/multiplier-theorem-for-difference-sets/3605AC97AAFC427E580F3BBE992F1458). The claims here concern the stated scanner. Historical priority and physical interpretations require separate evidence.

The [replay guide](REPLAY.md) covers the 392-module focused build, all 42 additions and their source hashes. The formalization includes the arithmetic, Fourier and counting arguments.
