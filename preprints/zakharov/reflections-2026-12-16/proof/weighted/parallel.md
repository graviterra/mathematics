# The parallel-chord budget gives 115 in the restricted family

Keep the geometric hypotheses and notation of the [116 argument](exceptions.md). We use the two palette inequalities there as written inputs. In particular assume the flat caps 2,4,9,32, at most eleven old pairs per fixed center on a carrier and the size-or-chord restriction on each individual exact singleton or pair family. A carrier is a maximal marked face. A site is private to a carrier if it is a nonvertex lattice point carried only by that face. A site is active when it is the midpoint of two old vertices. Section 3 of the [weighted calculation](stronger-weights.md) supplies the reservations and bounds on vertices of private colors.

Lean proves the [parallel-chord cap](../../lean/TetraStereo/Combinatorics/TernaryCollapse.lean) on actual unit configurations and the [final numerical implication](../../lean/TetraStereo/Combinatorics/TernaryTight.lean) from the table and sums below. The geometric bridge between these statements is a written proof. This does not bound the unrestricted maximum by 115.

## Counting private pairs

Work towards a contradiction with n ≥ 116. The incidence estimate 33M ≥ 2n − 64 + M gives M ≥ 6 carriers. For each carrier let c count its private binary colors, t count old vertices in those colors, h count old same-color pairs at its private sites and g be the net reserved payment in each palette. The new e is **twice** the correction allowed in the next section. Lists are ordered by t.

| Private family | c | t | h at most | g | e |
|---|---:|---|---|---:|---|
| U, one site | 1 | 0 | 11 | 1 | 0 |
| D or L, two sites or a collinear family | 2 | 0,1,2 | 24,20,16 | 1 | 9,9,0 |
| T, three noncollinear sites | 3 | 0,1,2,3,4 | 33,26,23,17,11 | 0 | 16,16,13,6,0 |

Put an edge between old vertices for each private midpoint. For collinear centers, a connected component off their line lives on two parallel lines exchanged by reflection through any of the centers. Each line holds at most two old vertices. A component on the center line has at most one edge. The nontrivial components are paths on at most four vertices or four-cycles. A path on s vertices supplies s−2 chords in the center direction by moving two edges at a time. A four-cycle supplies two. These chords are distinct and disjoint, since no three old vertices are collinear.

Let v count the nonisolated vertices and k the cycles. The [projection theorem](../../plane/README.md) in dimension four gives

    2h − v − 2k ≤ 9,    2k ≤ 9.

Thus h ≤ 24. With only two fixed centers a cycle is impossible, since alternating reflections translate by a nonzero displacement. Hence h ≤ 20 for two centers. For L with t positive the matching old vertices lie on the center line. With t = 1 an off-line component has room for at most three vertices by the plane cap, giving h ≤ 20 by the chord inequality. With t = 2 only a matching is possible. The same matching bound holds for D at t = 2 since reciprocal extensions leave both sites inactive.

## Paying for a fourth degree-two vertex

For each remaining binary color let s,d,p count its old vertices, carrier incidences and unordered pairs. For s ≥ 5 all vertices have degree at least two. Let k count its degree-two vertices. Use r = max(k−3,0), and put r = 0 at s ≤ 4. Then d+r ≥ 3s−3 for s ≥ 5.

The carrier sets on the k vertices are pairwise intersecting two-element sets, a star or a triangle allowing repeats. The [previous classification](exceptions.md#an-intersecting-family-of-two-element-sets) applies for k ≥ 5. At k = 4 one set cannot be repeated four times. A star with three or more different sets has at least five cross-pairs among the four vertices. At most one midpoint can be repeated, so all cross-midpoints are collinear by the hypothesis. Project modulo their line. Representatives of three different sets have projections whose pairwise sums all equal the same vector. They must have identical projection, contradicting the line cap.

Use cost one for a four-cycle or a star with three leaves, and half for a star with two leaves. These stars are in the graph of old vertices and private midpoints. The following arrangements pay r.

| k | Multiplicities of the two-element sets | Charges |
|---:|---|---|
| 4 | 3,1 or 2,2 | One three-leaf star or one cycle |
| 4 | 2,1,1 on a triangle | Two two-leaf stars |
| 5 | 3,1,1 on a triangle | Two three-leaf stars |
| 5 | 2,2,1 on a triangle | One cycle and two two-leaf stars |
| 6 | 2,2,2 on a triangle | Three cycles |

Each charged subgraph in one color uses a different carrier. On a fixed carrier the charged subgraphs in distinct colors are vertex-disjoint. Cycles of the indicated kind require collinear centers, by the four cross-midpoints argument in the previous note. Three-leaf stars require noncollinear centers. For D or L each cycle supplies two parallel chords and each two-leaf star one, proving the e bound. No charge is possible on a matching.

## Three noncollinear sites

For T let S count charged stars with three leaves and B those with two. Then 4S+3B ≤ 32, so 2S+B ≤ 16. To refine it, draw an arrow r → q between sites for each old extension z = 2q−r. The arrows are in bijection with the t old vertices of private colors by noncollinearity and the midpoint rule. Reciprocal arrows make their sites inactive by the odd-denominator argument in [the weighted note](stronger-weights.md).

If both sites of an arrow are active, their minimal faces satisfy Fᵣ strictly contained in F_q. Indeed q is between r and z. If the faces were equal, write 2q = x+y for old vertices x,y. All three old vertices x,y,z are in the common face, so r = x+y−z is an integral affine combination there. It is also a strictly positive rational average of all the vertices of its minimal face, a contradiction. A proper boundary site contributes at most four pairs by the three-flat cap. This gives h ≤ 33,26 for t = 0,1 respectively.

For t = 2, at most two active sites give h ≤ 20 and 2S+B ≤ 9 by the two-center argument. With three active sites and distinct sources, two boundary sites give h ≤ 19. Every charged three-leaf star uses both boundary sites and every two-leaf star uses at least one, so 2S+B ≤ 8. For a common source r the two old extensions from r are isolated. Any partner of one would have its binary color, hence would be another extension from r. Their mutual midpoint is not one of the three sites. On the remaining at most 30 vertices the two targets have at most ⌊(30+9)/2⌋ = 19 edges, and r contributes at most four. Thus h ≤ 23. Since S ≤ 4 and 3S+2B ≤ 23, we have 2S+B ≤ 13.

For t = 3 a reciprocal pair leaves at most one active site. Otherwise the arrows orient the three edges of a triangle. With two active sites at least one is on the boundary, giving h ≤ 15 and 2S+B ≤ 4. With all three active the minimal faces form a strict chain. Their dimensions are at most 2,3,4, with respective pair caps 2,4,11. Thus h ≤ 17 and the first two sites pay 2S+B ≤ 6. With t = 4 a reciprocal pair is unavoidable, giving h ≤ 11 without any stars. This completes the table and proves 2∑r ≤ ∑e.

## Numerical certificate

Use H for all nonprivate same-color pairs. The [two palette inequalities](exceptions.md#two-ranges-of-m) and the remaining-color budgets give

    5H + 44∑g ≤ 24(275−2n)         for 6 ≤ M ≤ 7,
    56H + 495∑g ≤ 264(275−2n)      for M ≥ 8,
    ∑s + ∑t = n,    ∑d + ∑t ≤ 32M,    ∑p ≤ H + ∑h.

Include all 32−∑c remaining colors, even empty ones. Keep d ≥ 3 for s = 3 and d ≥ 7 for s = 4 from the earlier count. [Pointwise inequalities](../../lean/TetraStereo/Combinatorics/TernaryChords.lean) and [summation](../../lean/TetraStereo/Combinatorics/TernaryTight.lean) yield the following contradictions.

| M | Lower bound per remaining color | Summed inequality | Minimum violation at n = 116 |
|---|---|---|---:|
| 6 or 7 | p+3d+3r ≥ 16s−37 | 256n ≤ 25040+612M | 372 |
| 8 | 2p+2d+2r ≥ 17s−42 | 1004n ≤ 110232+756M | 184 |
| ≥9 | 4p ≥ 21s−66 | 822n ≤ 102168−803M | 411 |

At n = 115 the numerical conditions admit nine U carriers with h = 11 each, H = 131 and 23 remaining colors with (s,d,p,r) = (5,12,10,0). There are 276 incidences and 230 pairs, and 56·131 + 495·9 = 11791 ≤ 11880. This tests exactly where this relaxation stops. There is no claim of geometric realization.

