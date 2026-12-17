# A forty-third point would limit the number of readings to ten

Suppose a rational unit configuration in dimension five has at least 43 labels. A ternary reading is an affine function taking values in {−1,0,1}. Count nonconstant readings up to overall sign. If the linear parts span the five-dimensional dual, there can be **at most ten readings**. The [four-reading theorem](../width/README.md) gives the same number if the span has dimension four.

Eleven readings in rank five would create three triangles on one reading or describe the entire configuration as circulations on one of two small graphs. Both alternatives fall short of 43.

## Three triangles on one reading

Use a basis of five readings as coordinates. By the [change of basis argument](READINGS.md) the linear parts are totally unimodular. Every nonconstant reading uses all three values. Every dependent triple of distinct directions, called a triangle, has a relation with coefficients ±1. Include two of its directions in a basis and expand the third. The [doubled triangle argument](LAYERS.md#an-extra-restriction-at-forty-three) shows that the corresponding affine relation has zero constant.

Suppose e belongs to three triangles. Project the other linear parts modulo e. By [the determinant argument](READINGS.md#counting-directions), each doubled direction has exactly two lifts up to sign, the lifts differ by e after orientation, and distinct doubled directions are independent. Thus in suitable signs the seven readings are

    e, u₁, u₂, u₃, u₁−e, u₂−e, u₃−e.

Complete the first four by another reading z. In the coordinates (e,u₁,u₂,u₃,z) only 129 grid sites are possible. Exactly 81 have e = 0. On either other layer the three u coordinates have two choices each.

Use the [halfspace argument](BOUND.md) restricted to these 129 sites. The normals come from the four-row signed minors on the 64 directions up to negation. For a normal (a,b₁,b₂,b₃,c) record t = 2a + b₁ + b₂ + b₃. Replacing a single uᵢ by e−uᵢ negates bᵢ and leaves t fixed. Central reflection permits t ≥ 0, and z can independently change sign. Sort the absolute leaf coefficients. The canonical first coefficient is half the difference between |t| and the sum of the three absolute leaf coefficients. This gives exactly 185 regions. The greatest of the exact weighted bounds is 4,251,866,612 / 100,000,001 < 43.

## When each reading appears in at most two triangles

Choose eleven readings including a basis. The [binary reduction and sign proof](FLOW.md) give exactly two graphs. In each, a label specifies an edge flow with all values in {−1,0,1}. Five free edges determine the rest. They give affine coordinates on the labels. The two possible sets of sites have sizes 73 and 75, including zero. The complete sets admit the following upper bounds without imposing any further halfspace.

| Sites | Verified cover cost | Integer bound |
|---:|---:|---:|
| 73 | 2,020,000,079 / 50,000,001 | 40 |
| 75 | 4,176,470,708 / 100,000,001 | 41 |

These exclude the remaining possibilities. At most ten readings can occur.

The [checker](stars.py) reconstructs the signed minors, uses the two matrices from [flow.py](flow.py) and verifies [187 covers](stars.json) by the same integer inequality as the [grid bound](BOUND.md). The [replay](stars.log) and proof are independent of the earlier numerical bound of twelve. The total unimodularity and counting lemmas in that argument are inputs.
