# Six-site recovery by symmetry, quadratic fits and single exchanges

[**Download the 421-module reproduction archive**](reproduction.zip) · [Binary ring study](../)

[Core proofs](../lean/TetraStereo/Combinatorics/FourLawVResults.lean) · [Single-exchange theorem](../lean/TetraStereo/Combinatorics/FourLawVLocal.lean) · [Finite audit](FINITE.md) · [Lean replay](REPLAY.md)

**The universal upper bound of six for prime lengths remains open.** Six is necessary at length 11. The results here prove new sufficient conditions, constrain the geometry of any counterexample and cover every binary class in a finite audit of five prime lengths. No priority claim is made.

## Observation model

A binary ring is a word x on the residues modulo n. Each measurement chooses six offsets with the first set to zero. It counts how many starts a and steps d give odd parity on the sites a + d times each offset. All modular steps enter the count, including zero. Repetitions are allowed. The observation is the whole table. The equivalence relation allows translations, invertible changes of step and global exchange of the colors. See [the table](../lean/TetraStereo/Combinatorics/FourParity.lean) and [the views](../lean/TetraStereo/Combinatorics/FourReconstruct.lean).

For odd n, equality of the tables permits aligning the colors so both words have the same number k of marks. The earlier oriented moment theorem then gives equality of the affine averages of polynomials of degree at most six in the binary labels. All uses of this reduction in the new proofs are checked in Lean.

## 1. Symmetry can supply missing measurements

Suppose p is an odd prime and the reference word is fixed by multiplication by u about some center c. Write s for the multiplicative order of u. A sufficient condition for exact recovery against every rival is

    s⁵ > (p − s)³.

The center and the rival's symmetry are unknown to the observer. In fact the two words must have exactly the same centered multiplier group if their records agree. [Order bound](../lean/TetraStereo/Combinatorics/FourLawVOrder.lean) · [Inherited symmetry](../lean/TetraStereo/Combinatorics/FourLawVSymmetry.lean) · [Shared group](../lean/TetraStereo/Combinatorics/FourLawVNecessary.lean)

The argument has three parts.

1. A multiplier symmetry preserves the step-indexed table of triple correlations. The six-site table supplies second moments of those channels. Their Fourier supports agree, so the same shift fixes the rival's channels. Triple reconstruction on the prime additive group gives the rival's multiplier up to translation. Solving a single linear equation gives its center. This step uses no numerical size hypothesis.
2. Averaging over the unknown origin ordinarily retains products of Fourier coefficients only when the frequencies sum to zero. Centered symmetry lets each frequency move independently by a power of u without changing the product. It is enough that every six nonzero frequencies can be made to sum to zero this way. Under that condition all homogeneous sixth moments of the nonzero modes are available. [Moments](../lean/TetraStereo/Combinatorics/FourLawVMoment.lean) · [Independent moves](../lean/TetraStereo/Combinatorics/FourLawVCircle.lean)
3. Subtracting the central label cancels the absent zero mode exactly. After normalization the result is a binary function on the nonzero sites indicating disagreement with the center. The sixth power removes its global sign. Repetition of one site converts the homogeneous sixth moments into every shorter nonempty product because an indicator is idempotent. The earlier six-point theorem for rational signals on cyclic groups now reconstructs the function on the multiplicative group up to one common multiplier. [Contrast](../lean/TetraStereo/Combinatorics/FourLawVContrast.lean) · [Binary reduction](../lean/TetraStereo/Combinatorics/FourLawVBinary.lean) · [Recovery](../lean/TetraStereo/Combinatorics/FourLawVOrigin.lean)

For the numerical test, sum a nonzero character over its s rotated frequencies. Call the resulting function W. Its value at zero is s. Orthogonality gives total squared norm ps, so the nonzero sites carry energy s(p−s). Each nonzero orbit has s equal values, giving |W|² ≤ p−s there. For a product of six such functions, bound four factors pointwise and the remaining two by the arithmetic mean of their squares. The nonzero sites then contribute at most s(p−s)³ in absolute value. At zero the contribution is s⁶. Strict dominance forces a nonzero full sum. Character orthogonality then forces a choice of rotations with zero frequency sum. The proof does not require independence of the six original frequencies. [Energy](../lean/TetraStereo/Combinatorics/FourLawVSum.lean) · [Pointwise estimate](../lean/TetraStereo/Combinatorics/FourLawVLimit.lean) · [Expansion](../lean/TetraStereo/Combinatorics/FourLawVJoint.lean) · [Dominance](../lean/TetraStereo/Combinatorics/FourLawVTail.lean)

## 2. A weighted quadratic test on any odd ring

Keep the distinct affine presentations of x that have a mark at zero. Write B for these rooted blocks, N for their count and r for the dimension of the restrictions to B of all real polynomials of degree at most two. For a target block b and a block z let D(b,z) count the marks of b that are absent in z. The following strict inequality for a single quadratic f certifies recovery against all rivals.

    Σ over z in B of f(z)² (1 − D(b,z)) > 0.

The degree cost is exact. Rooting costs one, squaring a quadratic costs four and the missing-mark count costs one. Equal tables transfer positivity to the rival's rooted blocks. Uniform presentation multiplicities are positive and need not be assumed equal across words. Since the blocks have equal weight, every different block misses at least one mark. A positive sum forces the target itself to occur. [Uniformity](../lean/TetraStereo/Combinatorics/FourLawVUniform.lean) · [Weighted test](../lean/TetraStereo/Combinatorics/FourLawVWeighted.lean)

## 3. A distance theorem even when exact recovery is uncertain

Let d be a lower bound on D between every rooted block of x and every rooted block of the aligned rival. Then for every real t the six-site tie implies

    d r ≤ [(k−1)(1−2t) + (n−1)t²] (N−r).

For n > 1 choose t = (k−1)/(n−1). Put C = (k−1)(n−k)/(n−1). This gives the following useful thresholds for a nonempty rooted orbit.

| Strict condition | Consequence |
| --- | --- |
| C(N−r) < r | Exact reconstruction |
| C(N−r) < 2r | Any inequivalent rival must be a single exchange up to the allowed views |
| C(N−r) < (m+1)r | Some aligned rooted presentations differ by at most m replacements |

With t = 1/2 the simpler sufficient test is (n−1)(N−r) < 4r. These are one-sided guarantees. Failing any one threshold leaves the answer undecided.

To see why the deficit N−r appears, let P be the orthogonal projection onto the quadratic test space, and Q = I−P. The squared entries of P and Q coincide off the diagonal, where the distance is measured. Center the nonroot coordinates at t. The dot product of the centered vectors of b and z is the bracketed expression above minus D(b,z). This matrix is positive semidefinite. Its entrywise product with the entrywise square of Q is again positive semidefinite. Summing all entries and using the trace of Q bounds the distance weighted by squared entries of P. Transferring each row test to the rival gives the lower bound d r. [Residual projection](../lean/TetraStereo/Combinatorics/FourLawVResidual.lean) · [Positivity](../lean/TetraStereo/Combinatorics/FourLawVSchur.lean) · [Rank bound](../lean/TetraStereo/Combinatorics/FourLawVImproved.lean) · [Distance](../lean/TetraStereo/Combinatorics/FourLawVNear.lean)

## 4. One exchange turns a pair correlation into a discrete derivative

For a move from i to j, let x and y denote the two 0/1 words, h = j−i, A the registered pair counts and G(t) = x(i+t) − y(j−t). Direct expansion gives

    Aₓ(t) − Aᵧ(t) = G(t) − G(t+h).
    Σ for q from 0 to m−1 of [Aₓ(qh) − Aᵧ(qh)] = −G(mh).

Every such prefix sum lies in {−1,0,1}. If the pair counts are equal at every registered offset on a prime ring, then h generates all the sites and G vanishes everywhere. The move gives a reflection. [Derivative](../lean/TetraStereo/Combinatorics/FourLawVDerivative.lean) · [Integration](../lean/TetraStereo/Combinatorics/FourLawVIntegral.lean)

Under the second threshold, testing at most k(n−k) individual moves is equivalent to testing every possible rival of the reference. At odd prime length the moves that preserve registered pair counts are automatically harmless. This does **not** assume that pooled measurements reveal registered pair counts. The local test still compares the original table for moves that change those counts. [Transport](../lean/TetraStereo/Combinatorics/FourLawVExchange.lean) · [Exact local criterion](../lean/TetraStereo/Combinatorics/FourLawVLocal.lean)

## Open implication

A universal proof still has to exclude inequivalent words with equal measurements in the restricted [boundary theorem](../lean/TetraStereo/Combinatorics/FourLawVResults.lean). Both words would have to fail the weighted test in every presentation and color orientation. They would share the same centered multiplier group and the same missing pair characters, with incompatible phase requests. No multiplier in that group could close every six-tuple. The numerical scan supplies evidence through length 31 and no theorem about unbounded prime lengths.
