# Recovering a binary ring from its six-site parity table

[**Download the 456-module reproduction archive**](reproduction.zip) · [Binary ring study](../)

[Lean entry point](../lean/TetraStereo/Combinatorics/FourLawUResults.lean) · [Executable decoder](../lean/TetraStereo/Combinatorics/FourLawUExecute.lean) · [Finite experiments](FINITE.md) · [Verification](REPLAY.md)

**The unrestricted six-site upper bound at prime length is still open.** This supplement proves a data-based uncertainty test, supplies a decoder and proves that every prime ring of length at most 13 admits a recoverable presentation. The earlier work already established uniqueness at those small lengths. The present advance is a constructive guarantee for a specified decoder.

For an odd prime p, the decoder returns a nonempty set exactly when at least one of the two color orientations admits a positive weighted quadratic certificate. Every result it returns is a genuine affine and color view of the input. A failed search in both orientations leaves uniqueness undecided. The prime 2 uses a separate mass test.

## The observed quantities

The [parity table](../lean/TetraStereo/Combinatorics/FourParity.lean) counts starts and steps producing odd parity at six offsets. The first offset is zero, offsets may repeat, and the count includes the zero step. Translation, a change of invertible step and global color exchange are allowed. Six refers to the number of positions in one reading. The input can contain many readings.

Let B be the distinct affine presentations with site zero marked, k their common number of marks, and N their number. A rooted block b is forced if a degree-at-most-two polynomial f in the individual bits has

    Σ over z in B of f(z)² (1 − |b minus z|) > 0.

Here b minus z is the set of marks of b missing in z. Another ring with the same record must contain b after color alignment. The reason is that the score transfers between rings and every distinct block of equal weight misses at least one mark. [Original weighted test](../lean/TetraStereo/Combinatorics/FourLawVWeighted.lean)

## Recovering the moments without knowing the ring

For signs 2x−1, an even correlation over invertible steps is p² minus twice the negative count, minus p for the zero step. Padding with equal pairs and translating the offsets supplies all shorter even correlations. Summing the two-point correlations over both offsets gives p(p−1)(2k−p)². The two possible k values correspond exactly to the color orientations. For odd p the bias 2k−p is nonzero. Summing one extra sign over all offsets and dividing by this bias recovers an odd correlation. Expanding x = (1 + sign)/2 gives all binary moments through degree six.

Including the marked root as a factor leaves five degrees free. The rooted moments count repeated presentations with a uniform multiplicity. This multiplicity cancels in the sign tests and in normalized operators. [Even correlations](../lean/TetraStereo/Combinatorics/FourLawUMeasure.lean) · [Odd correlations](../lean/TetraStereo/Combinatorics/FourLawUOdd.lean) · [Weights](../lean/TetraStereo/Combinatorics/FourLawUWeight.lean) · [Rooted moments](../lean/TetraStereo/Combinatorics/FourLawUBits.lean)

## A directly observable uncertainty

Take any family F₁,…,Fᵣ of quadratic polynomials orthonormal in the sum inner product on B. Define the compressed site matrices and the kernel by

    Aₛ(i,j) = Σ_z zₛ Fᵢ(z) Fⱼ(z)
    P(b,z)  = Σ_i Fᵢ(b) Fᵢ(z).

The following is an exact identity.

    U = Σ_s tr(Aₛ − Aₛ²) = Σ_b Σ_z |b minus z| P(b,z)²
    r − U = Σ_b Σ_z P(b,z)² (1 − |b minus z|).

Orthogonality gives Σ_b Σ_z P(b,z)² = r. The diagonal contribution of each site gives tr(Aₛ), and the two-site product in the squared kernel gives tr(Aₛ²). Thus U < r guarantees at least one positive row score. For r > 0 this is the threshold U/r < 1. A strict inequality is essential. The criterion is sufficient, and the decoder can succeed even when this averaged test fails.

The code also defines this certificate directly on the measured data, using coefficient vectors and a moment bilinear form. Rescaling the vectors by the square root of the unknown presentation multiplicity proves that the observed formula has the required normalization. The actual decoder needs no orthonormalization, search over real bases or knowledge of the original ring.

[Energy](../lean/TetraStereo/Combinatorics/FourLawUEnergy.lean) · [Identity](../lean/TetraStereo/Combinatorics/FourLawUScore.lean) · [Data normalization](../lean/TetraStereo/Combinatorics/FourLawUObserved.lean) · [Observed criterion](../lean/TetraStereo/Combinatorics/FourLawUCriterion.lean)

## Reconstruction by extending prefixes

For an assignment b on a subset S, let H be its number of disagreements with z on S. Retain b if there is a quadratic f with positive sum of f(z)² (2 − H). This is a rational symmetric matrix test. The entries are sums of moments of order at most six including the root.

* A full assignment of weight k has H = 2 times the number of missing marks. Its test is exactly the original weighted test up to a positive factor.
* Truncating a successful assignment can only decrease H. The same f works on every prefix.
* A surviving prefix is within one bit of the corresponding restriction of some actual block. Otherwise every summand is nonpositive. The proof covers these prefixes by at most N(p+1) candidates without enumerating the original blocks in the algorithm.
* At the last stage the weight filter removes the one-bit alternatives. Every accepted full assignment is forced.

The decision procedure allows arbitrary real coefficients in the mathematical statement and uses rational elimination in the executable. A positive diagonal wins immediately. A zero diagonal with a nonzero off-diagonal also gives a positive direction. A zero row is dropped. A negative pivot is eliminated by completing the square. This handles singular matrices and redundant monomials.

[Prefix test](../lean/TetraStereo/Combinatorics/FourLawUPrefix.lean) · [Width](../lean/TetraStereo/Combinatorics/FourLawUSearch.lean) · [Success equivalence](../lean/TetraStereo/Combinatorics/FourLawUFinish.lean) · [Exact elimination](../lean/TetraStereo/Combinatorics/FourLawUSweep.lean) · [Quadratic representation](../lean/TetraStereo/Combinatorics/FourLawUBasis.lean) · [Matrix construction](../lean/TetraStereo/Combinatorics/FourLawUTable.lean)

## What is polynomial

For a valid table at an odd prime, the two orientations together require at most

    B(p) = 2 + 4p³(p+1)

prefix tests. Each matrix has (p+1)² rows, allowing duplicate coordinates and a constant. The Lean cost model bounds the rational multiplications, divisions and subtractions for Schur updates by 3 B(p) (p+1)⁶. The implementation includes a materialization step. The bound counts operations on exact rationals. It does not certify wall-clock time, memory, or a full bit-complexity analysis of the compiled implementation.

In ordinary arithmetic complexity, forming each entry also costs polynomial time. The mismatch sum has at most p terms, each binary expansion has at most 64 terms and each odd correlation uses at most p even ones. For bit sizes, a common input denominator can be taken to divide 64 times the absolute bias. Each nonzero pivot produces Schur entries expressible using ratios of minors of the initial matrix. Standard determinant bounds therefore keep their bit sizes polynomial in p. This last argument is explanatory and is outside the Lean cost theorem. The mathematical input is a table indexed by offsets, so the complexity parameter is p.

[Decision bound](../lean/TetraStereo/Combinatorics/FourLawUOutput.lean) · [Update bound](../lean/TetraStereo/Combinatorics/FourLawUMeter.lean)

## Why thirteen can be resolved analytically

For a presentation z let m be its overlap with a fixed k-mark word x. Over all p(p−1) affine maps, the sum of m is (p−1)k² and the sum of m(m−1) is k²(k−1)². An affine map sends any ordered pair of distinct sites to any other such pair exactly once.

If every rooted test fails, sum the inequalities over all possible marked roots. For any quadratic q the result is a nonpositive sum of

    m (1 − d) q(d)²,  with d = k − m.

At p = 13 and k = 6, use q(d) = (d−3)(d−4). The gain is −16 at m = 1 or 4, zero at 0, 2, 3 and 5, and 864 at 6. It dominates −8(m−2)(m−3). The identity map contributes an extra 960 beyond that floor. The two moment identities give a total lower bound of −864 + 960 = 96. This contradicts simultaneous failure of all roots.

For one through four marks, an elementary filter works at every prime length. For five marks an even stronger choice is q(d) = (4−d)(5−2d). Its gain dominates −2m(m−1) and the identity gives an extra 2,040. The sum of the negative floor is −800 at every prime. This proves the five-mark case without a length restriction. A constant word can be oriented with every site marked. Together these results give the all-word guarantee through 13 without an exhaustive table comparison.

The two-point estimate also credits every affine map preserving x, since each contributes full overlap. For k = 6, two or more such maps suffice. For k = 7, five or more suffice. These are sufficient counts and include the identity. [Multiplicity theorem](../lean/TetraStereo/Combinatorics/FourLawUMultiplicity.lean)

[Two moments](../lean/TetraStereo/Combinatorics/FourLawUSecond.lean) · [General certificate](../lean/TetraStereo/Combinatorics/FourLawUEnvelope.lean) · [Specific polynomials](../lean/TetraStereo/Combinatorics/FourLawUSparse.lean) · [Coverage](../lean/TetraStereo/Combinatorics/FourLawUThirteen.lean)

## Remaining question

The universal implication would follow if every prime-length word or its color exchange had a positive weighted certificate. The formal development proves that implication and the sharpness of six over lengths with total decoder coverage. It does not prove that the decoder always succeeds. A collision at order six would force an empty output, failure of the observable uncertainty test, and the previous spectral and geometric restrictions. The converse from emptiness alone has not been established.
