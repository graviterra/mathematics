# A sharp twenty-point extension theorem in four dimensions

A [nine-point prism](PRISM.md) has a corner triangle and three pairs above its edge midpoints. Let A have nonzero rational heights. Choose the independent coordinates (y,z,w) from the redundant frame x+y+z=2, with height w. In these three coordinates put B = (2,2,0).

**Theorem.** In four-dimensional rational space take two parallel layers, one containing A and the other a translated copy of −A. Any unit configuration containing them has at most **20** points. The bound is attained for every choice of the three nonzero rational heights. Unless their absolute ratios are a permutation of 2:1:1, there are only two possible extra points and both can be added together. Two layers with the same orientation instead leave room for no additional points.

This result concerns a specified family of configurations. The lower bound L(4) ≥ 20 was already known. The proof below is written mathematics.

## Why there is only room for two

Normalize the layer coordinate t to zero and one and use an affine shear to remove the two translations. Thus the two layers are (0,A) and (1,−A). No other point is in their three-flats by the nine-point cap. Work over arbitrarily large good primes. A putative additional point (t,v) can be combined with k copies from the first layer and l copies from the second, where l represents −t in [0,p−1] and k = p−1−l. This makes the layer sum zero. Consequently −v must be missing from kA−lA or we have a nonconstant zero sum of length p.

The [signed classification](SIGNED.md) gives just two possibilities for an ordinary height triple,

    (−1,B)     or     (2,−B).

Identities here transfer to the rationals because the list is finite and a nonzero rational can vanish at only finitely many good primes. For equal orientations, the [fixed prism theorem](PRISM.md) leaves no possibility.

In the exceptional case put the doubled height opposite x. The two families of missing points require the extra point to satisfy

    v = (1−t,1−t,0)     or     v = (−t,−t,0).

These are two lines. The first contains the x corner at t = 1 and the second the x corner at t = 0. Each can therefore contain at most one additional point.

## Both points really fit

Take the twenty points at t = −1,0,1,2 just described. We prove the zero-sum test for every sufficiently large prime p, which implies the rational unit test by the [comparison lemma](README.md#one-direction-with-arbitrary-lengths). Keep the redundant coordinate x = 2(1−2t)−y−z. The outer points have triples (2,2,2) and (−2,−2,−2), both at height zero.

Within any one prism, a p-term zero sum must stay on one edge of the base triangle. The nonnegative coordinate totals are multiples of p adding to 2p, so one is zero. Each side is a parallelogram in the slice, affinely equivalent to a binary square. Its p-term zero sums are constant, by looking at each binary coordinate. The reflected prism has the same property.

For a sum using several layers let u,k,l,v be the respective multiplicities in increasing order of t. The layer sum −u+l+2v is either 0 or p. By the involution (t,a) ↦ (1−t,−a) arrange that it is zero. Then

    u = l+2v,     k = p−2l−3v.

In each of the three barycentric coordinates the difference of the two prism totals lies in [−2l,2k] and equals −2(l+v) modulo p. Its only possible integer values are −2(l+v) and p−2(l+v). Indeed a mixture has l+v > 0, so 2p−2(l+v) exceeds 2k. The three differences sum to 2(k−l) = 2p−6(l+v), forcing exactly one lower value. This requires v = 0 and all negative prism entries at the corresponding corner. The positive entries then stay on the opposite edge. Their other two totals both equal k = p−2l, which is odd. The number of midpoint entries is odd and strictly less than p, so the signed heights on that edge cannot sum to zero. This proves simultaneous attainment.

## A five-dimensional consequence

Suppose there are four full parallel three-flats with projections at the corners of a planar trapezoid. On one parallel side both fibers are A, on the other both are −A. Assume the translations of the four copies are restrictions of **one affine function** on the projection plane, so they can be removed simultaneously. Then there are at most **40** vertices.

Write t for the affine function taking values zero and one on the two sides. For any additional projected point, p−1 choices of the four projected corners can offset it by the [equal-summand lemma](README.md#why-equal-summands-cover-every-point). The resulting counts again satisfy l = −t modulo p. Ordinary heights therefore put every extra point on one of two lines, at t = −1 and t = 2, each with its fiber coordinates fixed. In the exceptional case the two formulas above instead specify two affine planes. Each contains two original corners, one in each of the two copies on the relevant side. A plane holds at most four vertices, leaving at most two further vertices on each plane. In both cases the bound follows.

Take the product of the twenty-point construction with {0,1} to attain 40. The last coordinate first confines any bad average to one layer. **A contender for 42 or 43 must depart from this pattern.** This argument allows arbitrary nonzero rational heights in the common prism. It does not bound general mixed orientations or unrelated translations by 40.


## A second construction in Lean

The [facet-pair theorem](../lean/TetraStereo/Combinatorics/TernaryCube.lean) proves a more flexible construction. Start with all corners of [−1,1]ᵈ in height zero. At each of the 2d facet centers attach a pair of heights ±h, choosing a different nonzero integer h independently for each face. For every odd d ≥ 3 these 2ᵈ + 4d points are unit. In a purported comparison the odd sum of the cube coordinates forces a common facet. On that facet h times any other cube coordinate plus or minus the height takes only the two values ±h, so every coordinate is fixed.

For d = 3 this gives twenty points with six independent height choices. The construction above is recovered by choosing equal absolute heights on opposite facets. In the four-layer coordinates take the three centered cube readings (x+2t−1,y+2t−1,z+2t−1). Their sum is 2t−1, so this change is invertible. The two outer points give opposite cube corners and the inner layers supply the other six corners and the six pairs. The upper bound for extensions is separate written work.
