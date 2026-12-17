# An unlimited plane of midpoint sites

Consider at most 32 vertices of a unit configuration in a four-flat. Let H be any affine plane in that flat. **At most 52 unordered pairs of distinct vertices have midpoint in H.** There is no restriction on how many lattice sites occur on H. This counts all such pairs, even without the same-color condition. We do not assert that 52 is sharp.

Take rational coordinates with H projected to zero. If H is not rational, first take the rational affine hull of the midpoints under consideration and extend it to a rational plane. Write nᵥ for the number of vertices over v. Each fiber has at most four vertices. The [planar projection theorem](README.md) gives at most four full fibers, meaning nᵥ = 4. Their projections have no three collinear. Only opposite fibers contribute, with the origin contributing binom(n₀,2).

If at most two fibers are full, the pair count is at most

    (1/2) Σ nᵥ² ≤ (3/2) Σ nᵥ + 2·2 ≤ 52

by the arithmetic mean inequality. If four fibers are full, every other fiber has size at most one by the rigidity result. The same sum of squares gives at most (4·16+16)/2 = 40.

Suppose three fibers are full with no opposite pair among them. Assign a cost of 3/2 per vertex. A 4-by-3 coupling needs only 3/2 extra, a 4-by-2 or smaller coupling fits its cost, and the origin fits as well. Hence at most ⌊48+3·3/2⌋ = 52 pairs occur.

## Three full fibers including two opposites

Write the three projections as u, −u, v, an affine basis. Neither of the first two is zero. Consider w outside {u,−u,v,−v}. We claim the two fibers over w, −w cannot both have size at least two. This includes w = 0 if the origin has size at least two.

Work over a sufficiently large odd prime field retaining the affine basis, all distinct projections and all needed ranks and differences. Take the barycentric coordinates of w and −w in the displayed basis. Their sum is (1,1,0). For each of the two triples take the least nonnegative residues of its negatives. The first coordinates of the two resulting triples sum to p−1 exactly, and so do the second coordinates. The third coordinates sum to zero or p. Thus the sum of all six residues is at most 3p−2. Each triple sums to −1 modulo p, so **one triple must sum to p−1**. Two totals of at least 2p−1 would exceed the budget.

Use these p−1 multiplicities on the three full fibers and one occurrence of the corresponding extra projection. This projected sum is zero. The extra fiber has at least two points, so the [one-hole theorem](README.md#two-directions-with-arbitrary-shapes) lifts the projected sum to a nonconstant zero sum of length p. This contradicts the unit test for all sufficiently large primes.

The exclusion of ±v matters. A choice entirely over v could give a constant sum. Indeed a square base with full unit squares at three corners and a segment at the last passes the unit test. Put m = n_{−v} ≤ 3. The couplings over ±u and ±v contribute 16+4m. All others use at most three vertices on one side and one on the other, giving at most 3/4 of a pair per vertex. Thus the count is at most 16+4m+⌊3(20−m)/4⌋ ≤ 40. No choice of prime congruence class is needed.

This is a written consequence. It controls a plane of centers on a single carrier. Charging residue collisions for an arbitrary private family remains a separate problem.

