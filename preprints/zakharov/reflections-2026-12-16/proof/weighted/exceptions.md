# When an excess of degree-two vertices pays for itself

**Conditional theorem, 16 December 2026.** Under the sharp caps and the size-or-chord condition in [the preceding calculation](stronger-weights.md#4-range-of-the-same-argument), at most **116** original vertices are possible. The improvement comes from accounting for a rare configuration inside a repeated binary color. The configuration consumes some of the same four-cycles that limit the number of private midpoints.

This is a restricted-family result. At 122 vertices the quartic quotient has dimension four. The [four-site test](stronger-weights.md#2-what-changes-at-122) leaves open the possibility that a private family or an exact-pair family spans that quotient. Below 122 even four independent classes need not span it. No argument here rules out those possibilities in general.

## Hypotheses and arithmetic interface

Use the five-dimensional lattice and carrier conventions of the [first weighted argument](weighted-palette.md). Assume the flat caps 2, 4, 9, 32 in dimensions one through four and at most eleven pairs of original vertices opposite about any given point on a carrier. For each individual carrier and each individual pair of carriers, the nonvertex lattice sites with **exactly** that carrier set must number at most three or lie on a segment between two original vertices. We use the geometric payment lemmas and the two counts in [Sections 1 and 3](stronger-weights.md) as written inputs.

The [Lean arithmetic](../../lean/TetraStereo/Combinatorics/TernaryRange.lean) begins at the finite sums below. In its notation H counts **all** same-binary-color pairs whose midpoint is nonprivate, including the exact-pair terms. In the preceding notes H alone counted only the terms carried by three or more faces.

Let M count the carriers. For each carrier use the private-family types U, D, L and T from the preceding calculation. Denote by c its number of private colors and by t the number of original vertices in those colors. Let h count old pairs with private midpoint there. Let g be the net number reserved in both ternary counts after paying for splits. We may take a lower bound for g and upper bounds for h. Introduce an allowance e for exceptional incidences.

| Type | c | t | h at most, in order of t | g | e |
|---|---:|---|---|---:|---|
| U, one private site | 1 | 0 | 11 | 1 | 0 |
| D or L, two sites or a collinear family | 2 | 0, 1, 2 | 29, 22, 16 | 1 | 5, 0, 0 |
| T, three noncollinear sites | 3 | 0, 1, 2, 3, 4 | 33, 26, 26, 19, 11 | 0 | 4 |

On the remaining binary colors let s count old vertices, d their total number of carrier incidences, and p their unordered pairs. Include empty colors. Thus the number of remaining colors is 32 − ∑c, and

    ∑s = n − ∑t,    ∑d ≤ 32M − ∑t,    ∑p ≤ H + ∑h.

The sums over lowercase variables run over their respective families. We argue by contradiction with n ≥ 117. The incidence estimate of Section 3 gives 33M ≥ 2n − 64 + M, so M ≥ 6.

## An intersecting family of two-element sets

In a remaining color of size s ≥ 5 every vertex has degree at least two. A degree-one vertex could have at most three partners by the private midpoint bound. Write k for the number of degree-two vertices and r = max(k−4,0). Put r = 0 for s < 5. We have

    d ≥ 3s − 4 − r     for s ≥ 5,       ∑r ≤ ∑e.

To prove the second assertion, consider k ≥ 5. The two-element carrier sets must pairwise intersect by the midpoint property. If they have no common member, pick two different sets AB and AC. Any set missing A must be BC. All other sets are now among these three. First exclude a common member.

* A single repeated set AB cannot have more than three vertices. Four vertices give at least five distinct exact-pair midpoints. Indeed no three of the four vertices are collinear and only the diagonals of a planar quadrilateral could have a repeated midpoint. If the midpoints were collinear, fixing one vertex would force three collinear partners.
* In a star with multiple sets, take all vertices with one set and all remaining vertices. Their cross-midpoints are private on the common carrier. Two nonempty finite sets in real space of total size k have at least k−1 distinct sums, by ordering along a generic linear form. At least four cross-midpoints force collinearity. One of the groups contains three vertices, which would then be collinear by fixing one partner from the other group.

In a triangle the multiplicities of any two sets sum to at most four by the same cross-midpoint argument. Each individual multiplicity is at most three. Thus the only possible multiplicities, up to permutation, are (3,1,1), (2,2,1) and (2,2,2).

The (3,1,1) pattern consumes one four-vertex star on each of two distinct T carriers. Fixing either singleton and taking its three midpoints with the triple gives three noncollinear private points. For a given T carrier such stars in different colors are vertex-disjoint, so it can host at most eight. Each occurrence contributes one to ∑r and uses two stars, hence at most four per T carrier after summation.

Two doubled sets in a triangle give four old vertices with every cross-midpoint private on the common carrier. These midpoints cannot be noncollinear. Four distinct private points would have to lie on one line, and equality of any two cross-midpoints forces the two segments to be parallel with equal lengths. The four old vertices lie in a plane containing the common line of centers. None lies on the line, since then all four would lie there. No other old vertex can lie on it by the plane cap. Consequently this is an L carrier with t = 0 and exactly three private sites. The four edges make a four-cycle in its private midpoint graph. Its two repeated middle-site edges use two of at most eleven opposite pairs there. The cycles in different colors are disjoint, and within one triangle each pair of doubled sets uses a different carrier. Hence at most five such cycles are available per L carrier. The (2,2,1) and (2,2,2) patterns contribute respectively one and two to r while consuming one and three cycles. This proves the allowance bound.

## Two ranges of M

Use the two palettes of Section 3, first the full lattice-point count with weight one third for high-rank midpoints and then the count using admissible old payments. Give them respective weights 3/W and 1 − 3/W. Write w and v for the net contributions of one exact-pair family to these counts. After multiplying by W its contribution to the budget is at least

    (2 − 2/M) (3w + (W−3)v).

For 6 ≤ M ≤ 7 take W = 24/5. This expression is at least 5w + 3v. For M ≥ 8 take W = 33/7. It is then at least (21w + 12v)/4. Both pay the old pairs on that family by the table in Section 3 and the sharp pair bounds in Section 4. In particular three noncollinear active sites require at most nine payments. In both cases the inequality after averaging over the carriers is

    H + W(2−1/M) ∑g ≤ W(275−2n).

With six or seven carriers, this implies 5H + 44∑g ≤ 24(275−2n). For each remaining color, p + 2d + 2r ≥ 12s − 29. For s ≥ 5 this uses p ≥ 6s − 21 and the degree bound. At s = 4 use d ≥ 7, at s = 3 use d ≥ 3, and at smaller sizes the right side is negative. Every row of the private table satisfies

    145c − 50t − 5h + 44g − 10e ≥ 134.

Summing gives 108n ≤ 11240 + 186M. At M = 7 and n = 117 the left side exceeds the right side by 94.

With at least eight carriers use 56H + 495∑g ≤ 264(275−2n). Here 2p ≥ 11s − 36 follows from (s−6)² ≥ 0. On every private row,

    1008c − 308t − 56h + 495g ≥ 887.

Summing gives 836n ≤ 104856 − 887M. At M = 8 and n = 117 the excess is **52**, or 13/14 before clearing denominators. Both ranges exclude n ≥ 117.

[Pointwise inequalities](../../lean/TetraStereo/Combinatorics/TernaryPrice.lean) · [Summation and final inequalities](../../lean/TetraStereo/Combinatorics/TernaryRange.lean) · [Independent kernel replay](../../evidence/delta.log)

## Why the numerical argument stops here

At n = 116, M = 8 and H = 132, take seven profiles (c,t,h,g,e) = (1,0,11,1,0) and one profile (2,0,29,1,5). Use twenty-two remaining colors with (s,d,p,r) = (5,11,10,0) and one with (6,14,15,0). They have 256 incidences, 235 pairs and satisfy the stated budgets. This is an arithmetic witness only. [Two additional arguments](cubic-cycles.md) exclude its geometric realization under the stated assumptions.

