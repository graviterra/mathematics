# Every one of the 54 types blocks every rational extension

**Theorem.** Take any of the [4,096 cube templates](CLASSIFICATION.md) in its displayed integral coordinates. For **every odd integer p ≥ 3**, every target in (ℤ/pℤ)⁵ is a sum of exactly p−1 labels, allowing repetition. One can use at most **seven distinct labels** and use face centers from at most **two of the three axes**. The modulus need not be prime.

**Consequence.** No point anywhere in rational five-space can be added to any of the 54 affine types while passing the unit test. Choose an odd prime large enough to preserve distinctness and avoid denominators. Sum p−1 old points to the negative of the proposed point. Appending the point gives a nonconstant p-term zero sum for every sufficiently large prime, contrary to the [large-prime characterization](README.md#one-direction-with-arbitrary-lengths). Rational affine equivalences transport the obstruction back. This is inclusion-maximality. A larger configuration could avoid all these sets.

The proof below gives a bounded number of arithmetic operations on integers with O(log p) bits after input reduction. [Construct a witness](cube_cover.py) · [Verify the original summands](check_cover.py) · [Test log](check_cover.log). The covering argument is a written proof. Lean proves the zero-sum property in the other direction and the general implication from sparse coverage to a small obstruction.

## 1. Turn the spatial coordinates into capacities

Write p = 2P+1. For the transverse pair (x,y) of each label use the triple (2−x−y,x,y)/2. Division by two is legal. For a target pair (X,Y) the corresponding total is (−2−X−Y,X,Y)/2 because the number of slots is p−1. With eᵢ the three standard vectors and **1** the vector of ones, the choices are

| Spatial position | Available transverse triples |
|---|---|
| Any cube corner | eⱼ |
| Center colored Sᵢ | eⱼ + (3eᵢ−**1**)/2 |
| Center colored D | **1**−2eⱼ |

Here j is free in each slot. Reorder the three target residues as u = (A,B,C), with p−1 ≥ A ≥ B ≥ C ≥ 0. The sum is p−1 or 2p−1. Independently take the unique even representative of each spatial coordinate in [−(p−1),p−1]. Reflect and permute spatial axes, carrying their colors along, so the representatives satisfy 0 ≤ r₁ ≤ r₂ ≤ r₃ ≤ p−1. If the transverse sum is p−1, use corners only, with counts A,B,C. Each spatial sign can be chosen independently. Henceforth

    A+B+C = 2p−1,    (a,b,c) = (p−A,p−B,p−C),    a+b+c = p+1.

In particular a ≥ 1, b ≤ P, C = a+b−1 ≥ 1. We name transverse indices A,B,C even if their values coincide.

After specifying the center slots, subtract each D triple and each shift (3eᵢ−**1**)/2 from u. The remaining slots, including all shifts, offer free eⱼ choices. If d slots are D, it suffices for the three least residuals to sum to p−1−d. Indeed that is exactly the number of free slots. In particular **with no D, one zero residual suffices**, since the two others total at most 2p−2 and their sum is −1 modulo p.

If all n centers are on a single axis with representative r, the positive and negative sides can take up to

    h = P+r/2,    g = P−r/2

respectively. The remaining m = p−1−n corners supply any unused signs. For each other axis j, an even n needs rⱼ ≤ m. An odd n needs p−rⱼ ≤ m, using the odd representative rⱼ−p. Thus use **axis 3 with an even count n ≤ p−1−r₂**, or **axis 1 with an odd count n < r₂**. Only the middle spatial representative controls this decision.

## 2. The two counts available on any axis when b ≥ 2

Put E = 2b and O = max(1, p−2C, least odd integer ≥ a). There is an even schedule with at most E centers and an odd schedule with at most O on any chosen axis, respecting both sign capacities. These are existence bounds, with no assertion that every smaller count works.

**One color.** For Sᵢ let v,w be the other target values. Use 2(p−max(v,w)) for even parity or max(1,p−2 min(v,w)) for odd parity. The even count makes the larger untouched coordinate zero. The odd count makes the smaller one zero if it is at most P. Otherwise one shift gives residuals uᵢ−1, v−P, w−P. All schedules fit the respective bounds. For D, put the entire count n on vertex A and take the least integer ≥ a of the required parity. The residuals are

    n−a,    B−n,    C−n.

They are nonnegative because n ≤ a+1 ≤ C. Identical colors split freely between the two signs.

**Two shifts.** Use either pure schedule whenever its side has capacity. If neither fits, both capacities are positive. Write k for the omitted transverse index. For an even schedule, if k is A or B take 2(p−uₖ) shifts with any feasible split. The residual at k vanishes. If k is C take one of each, giving residuals A−P−1, B−P−1, C+1. The last is below p since C ≤ (2p−1)/3 and p ≥ 5. For odd parity, if C ≥ P any one shift works. If a shift selects C, one such shift works since A,B ≥ P+1. In the remaining case take p−2C in any feasible split, making the C residual zero.

**One shift and one D.** For odd parity the pure counts sum to at most p, since the D count is at most a+1 and C ≥ a+1. At least one fits, since two failures would require a sum of at least h+g+2 = p+1. For even parity, if both fail then

    p+1 ≤ 2b + a + (a mod 2) = p+1 + b−c + (a mod 2).

Thus c−b ≤ 1 and C ≥ P. Take one shift and one D. If C ≥ P+1, choose the D vertex i selected by the shift, leaving uᵢ and the other two values reduced by P+1. If C = P, then B = P+1 and A = p−1. Take D at C. For i = C the preceding residual formula applies. For i ≠ C the residuals are uᵢ−2, the other large value less P+1, and 1 at C. All these choices leave p−2 free slots.

## 3. The exceptional middle coordinate

If r₂ ≤ p−1−2b use the even schedule on axis 3. If r₂ > O use the odd schedule on axis 1. Failure of both forces

    a+c−b = p+1−2b ≤ r₂ ≤ O−1.

The lower endpoint is positive and exceeds p−2C−1 by 2a. Thus only the odd rounding of a can supply the upper endpoint. This forces b=c, r₂=a and a even. Now p=a+2b−1 with 2 ≤ a ≤ b. If either end of axis 1 has a shift, one such shift works since C ≥ P+1 and both capacities are positive. Otherwise both ends are D. When r₃ ≤ 2b−2 use a doubled slots on axis 1, all at vertex A. Hence assume r₃ ≥ 2b.

* If the negative end of axis 2 is D, take a−1 positive copies on axis 1 and two negative on axis 2, all D at vertex A. The 2b−3 corner slots have transverse counts (1,b−2,b−2). The three spatial residuals are r₁−(a−1), −(2b−3), r₃−p, odd and of magnitude at most 2b−3.
* Otherwise the negative end of axis 2 has color Sᵢ. Among indices other than i choose j maximizing uⱼ and let k be the remaining index. Take one positive D at vertex j on axis 1 and 2h shifts on the negative end of axis 2, where h=p−uⱼ−1 is a−1 or b−1. The residuals in order i,j,k are uᵢ−1−2h, 0, uₖ−1+h. The first is zero for i=A and b−a otherwise. They total p−2. With m=p−2−2h ≥ a−1 corners, the spatial residuals r₁−1, −(2b−1−2h), r₃−p are odd and have magnitude at most m.

## 4. The exceptional transverse triple

It remains to take a=b=1, so u=(p−1,p−1,1). For p=3 all four colors coincide modulo three. With r₂=0 take two centers on axis 3 with the required signs. Otherwise take one positive center on axis 1. Every shift contributes **1** modulo three, leaving the required free counts in both cases. Below p ≥ 5.

Call S_A and S_B heavy shifts. The following short list follows by subtracting the triples in Section 1.

* Two identical shifts work, by a zero residual at one of A,B. Any p−2 heavy shifts in any mixture work by a zero residual at C.
* One S_C works by the same zero residual, and one D at A leaves (0,p−2,0).
* Any p−1 D slots all at C give the target. One S_C with one D at C leaves (P−1,P−1,1).
* One S_A and two D at A leave (0,P−2,P). One S_A and L copies of D at C, with L the odd member of {P−1,P}, leave (p−2−L,P−L,L+1−P). The formulas for S_B exchange A and B.

If r₂=0 work on axis 3. Use two shifts of the same sign whenever available. If both sides are D or the only shift has capacity zero, use p−1 D at C. The remaining possibility is one available shift of capacity one and D capacity p−2. Use the corresponding mixture from the list, with one D at C for S_C or L for a heavy shift.

Suppose r₂ ≥ 2. On axis 1 use a single D at A or S_C if available with positive capacity. Henceforth every side there with positive capacity is heavy. If r₃ ≤ p−3 use two positive shifts on axis 1. If r₂=p−1 use p−2 heavy shifts on axis 1 in any feasible split. We now have r₃=p−1 and 2 ≤ r₂ ≤ p−3.

If the positive end of axis 3 is shifted use two of that shift. Otherwise it is D. If r₁ > 0 one such D at A works. We are left with r₁=0 and both ends of axis 1 heavy. Inspect the negative end of axis 2.

* **D.** Use one positive heavy shift on axis 1, say S_A, and two negative D on axis 2 at vertex A. The p−4 corners need spatial sums −1, r₂−p+2, −1.
* **S_C.** Use one such negative shift and one positive D on axis 3 at C. The p−3 corners need 0, r₂−p+1, −2.
* **Heavy.** Take p−r₂−1 negative shifts on axis 2 and r₂−1 shifts on axis 1, splitting the latter with one more positive than negative. These p−2 heavy shifts leave just one corner, with signs (−1,−1,−1).

In each case the indicated sums have the required parity and magnitude. This finishes the construction.

## 5. Seven old labels suffice

Arrange the nonempty center groups in a row, then the corner slots. Each group has one spatial side and one color. Keep a D group at its specified vertex. On the free slots, assign the transverse indices in order A,B,C, adding at most two cuts. In the corner block put all positive signs first independently in each coordinate, adding at most three cuts. A single center group therefore costs at most seven distinct labels. With two groups it suffices to save one cut.

Here is the shortcut used by the [constructor](cube_cover.py) before the regular schedules of Section 2. Put k = a rounded up to an even integer. When b ≥ 2, C ≥ P, r₂ > 0 and r₃ ≤ p−1−k, use a single shift on either end of axis 1 if one is available. Both capacities are positive, and the one-shift test applies. Otherwise take k positive D labels at vertex A on that axis. They fit since k ≤ P, by 3a ≤ p+1 for p ≥ 7 and direct inspection at p=5. This uses just one group.

For the remaining cases the following accounting covers every split in the construction.

* In a one-axis schedule with freely divisible counts between the two signs, fill the positive capacity first. If both signs are used, one corner sign is forced, saving a cut. The same holds for the p−2 heavy shifts of Section 4. If two spatial requirements coincide, those two cuts already coincide.
* In Section 2 the only other two-group schedules take one of each sign after both pure counts fail. For distinct shifts the only unsplittable case uses colors A and B. Their pure even counts sum to 2a+2b = 2C+2, hence C ≥ P by the two failures. For a shift and D we already proved C ≥ P. Both cases are even schedules on axis 3. Failure of the positive pure count gives P+r₃/2 < 2b, hence r₃ ≤ 4b−p−1 ≤ p−1−k. The last inequality follows from 2b ≤ p+1−a and k ≤ 2a−2 when a ≥ 2, and from 2b ≤ p−1 when a=1. The shortcut therefore applies unless r₂=0, in which case the first two spatial cuts coincide.
* In Section 3, the two-axis D schedule forces the second corner sign. The two-axis shifted schedule has a zero transverse multiplicity.
* In Section 4, when r₂=0 the first two spatial cuts coincide. In the last three cases, the two-D schedule has a zero transverse multiplicity. With one S_C and one D at C, the first free-label count is P−1. The shift precedes the corners and takes the first of these labels. The first transverse cut in the corner block is therefore at P−2, exactly the third sign cut since its desired sum is −2 in p−3 slots. The final heavy case has at most three center groups, two transverse cuts and only one corner.

Thus **seven distinct old labels** suffice. No claim of optimality is needed. The [direct verifier](check_cover.py) checks membership in the original template, positive multiplicities, support size, length and all five sums. The [independent sumset computation](check_extension.py) uses no scheduling formulas.

## 6. The zero-sum property in the other direction

Lean proves [hollowness for every odd modulus](../lean/TetraStereo/Combinatorics/TernaryTriangle.lean) for every coloring, even when the spatial cube has any odd dimension d ≥ 3. The number of labels in dimension d+2 is 3(2ᵈ+2d). Here is the argument.

In a zero sum of p labels, one spatial row must have nonzero integer sum since every label has odd spatial parity. That row is constant at an extreme, placing every point on one face. If another spatial coordinate varies, its sum is zero. Both corner and center labels occur, with an odd number of centers. For a shifted face, each of the two unselected transverse rows in the original triple has odd sum, is divisible by p and has sum strictly greater than −p. Both must reach at least p. Their combined sum is strictly below 2p because centers occur. For a doubled face, halve the transverse rows. The three sums total p, and each entry lies in [−1,1]. A nonzero sum forces the corresponding row to be identically one, since corners cannot be negative. In another row all corner entries are now zero and all center entries are odd, making its sum nonzero with magnitude less than p. Both cases contradict divisibility. Thus the site is fixed, and divisibility forces the triangle label to be fixed too.

**Sharpness.** If any shorter length m ≤ p−2 covered every target, take two distinct old labels x and y. Aim for −x−(p−1−m)y. Appending x and p−1−m copies of y would give a nonconstant zero sum of length p. Thus the exact first covering length is p−1.

Together with Sections 1–5, this makes every full template inclusion-maximal for the odd-modulus test as well as for rational unit extension. The [local obstruction](OBSTRUCTION.md) explains how the same computation produces an exact, small certificate in rational space. The [22-point reconstruction](EXTENSION.md) independently forces a unique completion for 33 types.

