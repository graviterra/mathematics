# Three odd coordinates force the middle count eight

Take a twenty-point unit subset of the ternary four-cube on which the first three coordinates have odd sum. The projection consists of cube corners and signed axes. Write C and A for their total populations. Every face diagonal lifts to a plane of capacity four, so summing over twelve diagonals gives 3C + 2A ≤ 48. Since A ≤ 12 by the line bound and C + A = 20, every axis is doubled and every diagonal is saturated. Opposite corner populations on each face sum to two. The diagonal graph is a pair of complete graphs on four vertices, one for each sign product. Hence each corner occurs once.

Consider a face diagonal. Call the two lifted corners U,V with heights u,v. The central axis has two lifts H,K of heights h < k. Then

    u + v = h + k.

Indeed, the midpoint height must lie strictly between h and k. Otherwise one axis lift is a convex average of other labels. For a unit gap this proves the claim by integrality. For gap two the axis heights are −1 and 1. If u + v = ±1, let W be the axis lift of that sign and W′ the other. The integral affine combination U + V − W is the central axis at height zero. It also equals the positive average of U,V,W′,H,K, a contradiction. This exhausts the possibilities.

The two diagonal sums agree on every face. Thus each coordinate edge increment is independent of the other two signs, so the corner heights are

    f(x) = a + (d₁x₁ + d₂x₂ + d₃x₃)/2

with integral increments dᵢ. Its range has width Σ|dᵢ| ≤ 2. The axis sums are 2a ± dᵢ in {−1,0,1}, so |2a| + |dᵢ| ≤ 1 for every i. If all increments vanish then a is an integer and equals zero. Otherwise a = 0, each nonzero increment is ±1 and the number of nonzero increments is even by integrality. Up to signed permutations this gives f = 0 or f = (x₁ + x₂)/2. Each axis pair is uniquely determined by its sum.

Both forms are unit. Subtract f from the height, leaving all corners at zero and each axis pair at opposite nonzero heights. An integral affine mean has odd sum in the three projected coordinates, so one coordinate attains a sign and the whole positive comparison lies in its face. There the only nonzero heights are ±g at the face center. For each remaining coordinate y the two readings y ± height/g only take the values −1 and 1. Any integral affine combination that is also a positive average of those values must have all values equal. The readings together distinguish every point of the face.

In each form the first three coordinates each have counts (6,8,6). The constant form has eight corners and no axis lifts at height zero. The second has four corners and four axis lifts at zero. In either case the other two levels each contain six. The [optional check](odd_three.py) verifies all 6,561 corner assignments, leaving one constant and twelve nonconstant choices. No coordinate can have nine points in its middle slice.
