# Twelve lines rule out a six-point gap

**For every prime *p* > 2<sup>1,048,576</sup>, the two five-dimensional maxima differ by at most five.** Lean proves both inequalities with no further geometric assumption.

[Main theorem](lean/TetraStereo/Combinatorics/ShortKernelFive.lean#L47) · [Replay guide](REPLAY.md) · [Full source and verification logs](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/kernel-2026-12-15/reproduction.zip)

Write *w*(*p*, 5) for the largest size of a set in the five-dimensional vector space over the field with *p* elements for which every zero sum of length *p* is constant. Repetitions are allowed. Write *L*(5) for the corresponding maximum number of vertices of a hollow rational polytope in dimension at most five, with the lattice intrinsic to each face.

## Why a witness on one side forces a witness on the other

The [preceding bound](https://github.com/graviterra/mathematics/tree/fa0330a4c7c9a71ddcfa0242e7da628e70367eea/preprints/zakharov/axes-2026-12-15) was six. The [rigidity argument](https://github.com/graviterra/mathematics/tree/4e07b6ad17e7ecd524cc38854d969c3a7cfe19b9/preprints/zakharov/rigidity-2026-12-15) showed that reaching six would require the answers 42 and 48, in either order, and *L*(4) = 21. In both cases one gets a particular 48-point configuration at some prime above the cutoff. That prime may differ from the prime being tested.

The key is to ask what a configuration of this kind would **imply**. [The transfer theorem](lean/TetraStereo/Combinatorics/ShortKernelFive.lean#L22) shows that it would force *L*(5) ≥ 48 and *w*(*q*, 5) ≥ 48 for **every** prime *q* above the cutoff. This contradicts 42 whichever way the gap goes. The theorem leaves open whether a configuration of this kind can exist when both maxima are large.

## How the lines determine the whole configuration

Project onto the twenty nonnegative integer quadruples summing to three. Three coordinates determine the fourth. Each of the twelve edge sites and four face centers carries three labels. The four vertices are vacant. Two additional coordinates separate the three labels at each occupied site.

One of the twelve lines goes through the following three sites.

| Position | Projected site | Labels |
|---:|---|---:|
| −1 | (2, 1, 0, 0) | 3 |
| 0 | (1, 1, 1, 0) | 3 |
| 1 | (0, 1, 2, 0) | 3 |

Permute the four coordinates to obtain all the lines. Reversing the orientation counts the same line twice in the Lean indexing. The proof uses the shared transverse coordinates, the zero-sum condition and the full chart hypotheses from the rigidity argument.

1. **Each line supplies equations.** Use the position on the line and the two transverse coordinates. On the [nine labels](lean/TetraStereo/Combinatorics/ShortKernelPatch.lean#L14), affine functions have a [basis of four integer rows](lean/TetraStereo/Combinatorics/ShortKernelNine.lean#L13) with entries of absolute value at most 2<sup>297</sup>. Taking minors gives small integer equations for membership in this space.
2. **Overlaps force the slopes to agree.** Each occupied site has [three affinely independent transverse points](lean/TetraStereo/Combinatorics/ShortKernelSlope.lean). Two lines agreeing there must use the same transverse coefficients. Each edge site connects two face centers, so the coefficients agree [across all the lines](lean/TetraStereo/Combinatorics/ShortKernelPropagate.lean#L54).
3. **Midpoints determine the remaining values.** Subtract the common transverse part. The two endpoint values on every line sum to twice the middle value. [These twelve equations](lean/TetraStereo/Combinatorics/ShortKernelAnchor.lean#L48) force the remaining values to be affine in the three projected coordinates. The [combined equations](lean/TetraStereo/Combinatorics/ShortKernelGlue.lean#L50) therefore have a solution space of dimension at most six, counting the constant function.

## A transfer criterion for other configurations

[The general criterion](lean/TetraStereo/Combinatorics/ShortKernelTransfer.lean#L71) also applies outside this tetrahedral chart. Take a qualifying configuration of at least two labels in dimension five at a prime above the cutoff. Suppose an integer matrix satisfies the following conditions.

- Its columns index the labels and its entries have absolute value at most 2<sup>2685</sup>.
- Every row sums to zero over the integers and annihilates the five coordinate functions over the prime field.
- Its kernel over that field has dimension at most six.

Then the same **size** is attainable on the lattice side and at every prime above the cutoff. [The lattice version](lean/TetraStereo/Combinatorics/ShortKernelTransfer.lean#L79) starts from a unit configuration with these equations over the rationals.

To see why, prescribe an integer reading of absolute value at most 2<sup>2685</sup> on any subset of labels. Asking whether it extends to a solution of the equations gives a linear system. With at most 126 labels, the augmented system has at most 127 columns, however many equations there are. [The minor bound](lean/TetraStereo/Combinatorics/ShortKernelRank.lean#L46) preserves the ranks of both matrices between the rationals and the large prime fields. Every extension used in the original [recursive test](lean/TetraStereo/Combinatorics/ShortKernelTree.lean#L42) remains available. A constant function and at most five other functions generate the new kernel, providing coordinates for a witness.

The exact value of *L*(5) and an explicit numerical threshold for equality in dimension five remain open. The bound of five concerns the difference between the maxima. It does not narrow the lattice maximum itself to five candidate values.
