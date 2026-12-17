# What disappears when one prism is reflected?

Fix a prime p ≥ 5. Take the [nine-point prism](PRISM.md) A with corners (2,0,0), (0,2,0), (0,0,2) at height zero and heights ±hᵢ above the midpoint opposite corner i. All heights are nonzero. The redundant coordinates on A satisfy x+y+z = 2. Take k choices from A and l from −A with repetition, **k+l = p−1**. Their sums lie in x+y+z = 2(k−l).

**A single reflected copy always opens a hole.** When the three heights are equal, replacing just one copy leaves exactly the point (−2,−2,−2,0) unreachable. There is one special shape where more points can disappear. Here is the complete complement of kA−lA.

| Condition | Missing targets (x,y,z,w) |
|---|---|
| l = 1 | (−2,−2,−2,0) |
| k = 1 | (2,2,2,0) |
| k and l odd, hₓ² = 4hᵧ² = 4h_z² | (2(k−l)−2t,t,t,0) for t = k and t = −l |
| Same height condition after permuting axes | Permute the answer in the same way |

Take the union of the rows. For the special shape one of the last two points already accounts for the single-reversal hole when a count is one. At most two points are ever missing. With either count zero use the [fixed-prism theorem](PRISM.md).

This is a written theorem. The [computation](check_signed.py) and [log](check_signed.log) check it independently over small fields.

## Why every hole is in the table

Assume k,l positive. For a missing target let d be the unique integer representing x in [−l,k]. Restrict each slot before its sign is applied to first coordinate 0 or 1. Choose t one-slots with signed count d. This is possible using just one sign, and adding a pair of opposite signs when room permits. Put r = p−1−t.

Use the [centered slice encodings](PRISM.md#a-coefficient-test-for-absence) and a = hₓ², b = hᵧ², c = h_z² of the prism proof. A sign σ substitutes σY,σW for Y,W. The centered diamond D is unchanged. The centered one-slice difference starts as

    E_σ = YW + σ(c−b)W³/6 + O(4).

O(j) collects terms of total degree at least j. Shift by exp((k−l−d/2−y)Y) exp(−wW), since k−l−d/2 is the signed sum of slice centers. Even t would give the nonzero central coefficient binom(r,r/2)(−a)^(r/2). Thus d is odd, cyclically for all three targets.

Pick a one-slot of sign ε. Replace its E by N or L from the fixed-prism proof, multiplying by ε to normalize the leading term. They begin with

    N_ε = W + εYW/2 + O(3),
    L_ε = Y + ε(c−b)W²/2 + O(3).

The first product before shifting is odd in W, forcing w = 0 as before. In the second divide the top coefficient by binom(r,j)(−a)^j with j = (r−1)/2. The horizontal shift contributes −a(k−l−d/2−y). Cubic corrections from other one-slots contribute (c−b)(d−ε)/6 and the selected slot contributes (c−b)ε/2. All moments below total degree 2p−3 vanish. Since x+y+z = 2(k−l), absence forces

    3a(y−z) = (d+2ε)(b−c).

For an **interior** representative −l < d < k both signs ε are available. For positive d choose d+1 positive slots and one negative slot at level one, reversing signs with |d| in place of d if negative. Subtracting the equations yields b = c and y = z. Apply this cyclically.

### At least two interior coordinates

Then all three squared heights agree and all three coordinates have one common integer representative d, necessarily interior. The odd integer 3d−2(k−l) lies strictly between −2p and 2p and is divisible by p, so is ±p. Negate and interchange k,l if needed to get −p.

Aim for totals (d+p,d,d). If d > 0 put all negative slots at the x corner. The required positive totals are (2(k−d),d,d). Take one xy and one xz midpoint with cancelling heights, then fill the remaining even counts by corners. If d < 0 put all positive slots at the x corner. The unsigned negative totals (2(l+d),−d,−d) work the same way. The first coordinate budget in either construction is at least two. There is no hole.

### Exactly one interior coordinate

Take x interior. Then y = z and b = c. By reversal assume the two equal endpoints are k. Now x = −2l in the field and the y test gives

    3b(k+2l) = (k+2)(b−a).

Since k+2l = −(k+2) modulo p and k+2 cannot vanish here (that would give x = k), this forces a = 4b. Both k and l are odd. This gives the special row.

### All representatives are endpoints

Two k and one −l miss the prescribed sum by l modulo p. One k and two −l miss by −k. Three k require k+2l = 0 modulo p, hence l = 1. The other case gives k = 1.

## Why every listed hole really is missing

For l = 1, moving the negative entry to the other side requires a sum of p−2 original entries equal to one original entry shifted by (−2,−2,−2,0). For a midpoint the three least nonnegative representatives sum to 3p−4, above the available total 2p−4. For a corner the totals are a permutation of (0,p−2,p−2), so the sum stays on one side of the triangle. There is an odd number of midpoint entries. Their signed heights cannot sum to zero in the field, since the common nonzero height is multiplied by an odd integer of absolute value below p. The case k = 1 is symmetric.

For the extra row normalize the heights to 2,1,1 by scaling and choosing signs. By reversal it suffices to take the target (−2l,k,k,0). Suppose it has a representation. For each coordinate i let Pᵢ,Nᵢ be the nonnegative integer totals before signs in the two groups. The differences lie in [−2l,2k]. For y,z each difference must be k or k−p = −l−1. For x it must be −2l or p−2l. The total forces exactly one coordinate to take its lower option.

* If x is lower, all negative entries are x corners and all positive entries lie on the opposite side. An odd number of yz midpoints again cannot cancel.
* Suppose y is lower. Then Nᵧ = Pᵧ+l+1, P_z = N_z+k, Pₓ = k−Pᵧ−N_z and Nₓ = l−1−Pᵧ−N_z. At least 1+Pᵧ negative slots are y corners. Each entry has absolute height at most two minus its x coordinate, with a saving of two for each y corner. Thus the absolute signed height is at most

      2(k+l) − Pₓ − Nₓ − 2(1+Pᵧ) = p−2 + 2N_z.

  In addition at least N_z positive slots are z corners, saving another 2N_z. This gives p−2. Each height has the parity of the x coordinate, so the total is odd because p−2l is odd. It cannot vanish modulo p. Interchanging y and z disposes of the final case.

## Two ways to read the exceptional shape

Write u = y−z. In the coordinates (x,u,w) the slice x = 0 has (u,w) = (±2,0),(0,±2), the slice x = 1 has all four sign choices (±1,±1), and x = 2 has just (0,0). Swapping u and w leaves the whole prism unchanged. One can choose either axis as the height direction. Both exceptional holes sit on the common axis u = w = 0.

A final independent slot changes the conclusion completely. With p signed slots, including any independent nonzero heights for the different prisms in these common coordinates, one can hit any first coordinate using the levels zero and one. The p selected planar slices are four-point sets with no three collinear. The [planar theorem](README.md) fills both remaining coordinates. This leaves open independent changes of the coordinate axes between the prisms.

