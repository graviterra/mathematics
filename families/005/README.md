# 005 · The distinguished parity obstruction

**How can two systems agree on every visible reading and disagree on parity?**

A pair of signs reports one bit. Equal signs give zero and opposite signs give one. Flip both signs of one pair in selected rows and its bit stays fixed. With some signs hidden, this freedom can change which integer points occur in the real span of the rows.

In a [two-piece example](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/RING_STATUS.md#when-every-piece-passes), each system gives every even ten-bit word exactly once up to reversing all signs. The [construction](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/tools/ring_join_depth.py#L51-L84) changes one pair on eight of the 32 local representative rows on one side.

| Measurement | Original | One pair changed |
|---|---:|---:|
| Visible words | 512 | 512 |
| Real rank / binary difference rank | 62 / 61 | 62 / 61 |
| Shared coordinate lattice modulo K | ℤ/16ℤ | ℤ/16ℤ |
| Distinguished element θ | 0 | 8 |
| Integer point with odd coordinate sum | Impossible | Possible |

The odd point cannot itself be a sign row. No additional reading appears.

## The test on a tree

At each vertex take a sign table of even width, closed under simultaneous negation of every sign, with constant product of signs. At each vertex give each incident edge its own pair of coordinates. Match the pairs at the two ends of the edge sign for sign, then erase those coordinates. Both readings must occur at each marked pair. Assume each vertex passes locally, meaning every integer point in its real span has even coordinate sum.

At each vertex choose an integer linear equation with all coefficients odd that vanishes on its local table. Add their restrictions to the shared coordinates to obtain b. Every shared coordinate appears twice, so b is even. Let K be the lattice of all sums of restrictions of local integer equations. In the quotient of the shared integer coordinate lattice by K, the class **θ = [b/2]** is independent of the choices and twice θ is zero.

[Theorem 3](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/join-note.pdf#page=5) gives an exact test. Parity survives precisely when θ vanishes. For nonzero θ let s be the largest integer such that θ is divisible by 2ˢ in the torsion subgroup. The least power of two that can serve as a common denominator for the erased coordinates of an odd witness is 2^(s + 1). Here θ = 8 gives s = 3 and denominator 16.

## What the evidence covers

[J01–J03](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/novelty/reviews/J.md#j01) identify the classical [Bockstein construction](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=312). The written construction realizes failure at every positive depth on any finite tree with an edge. Every proper connected subtree passes when cut markers count as exterior. This construction uses hidden signs.

[Four replays](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/join-parity.zip) include five trees and their 64 nonempty proper connected subtrees. A [separate calculation](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/papers/data/join-parity/reports/group.json) tests parity on a generator of the dual group in the example. The tree theorems have no Lean certificate here.

**Next test.** Can θ be nonzero at a genuine cut when every arm is observed and the complete sign solutions of homogeneous real equations give exactly the even words, each once up to reversal?

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
