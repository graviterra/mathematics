# Paying for a tetrahedron in the exterior count

We can include one more type of pair in the [exterior argument](OUTSIDE.md). Allow any number of exact BC families consisting of four affinely independent sites when B and C each have exactly one private site. We call these families tetrahedra. The other pair families not involving A are as in that argument. N counts exterior old vertices, U counts exterior ternary residues and m counts carriers other than A. All costs are lower estimates.

## A sharper incidence bound

Apply the [degree-two argument](../investigation/EIGHTCARRIER.md) to the old vertices outside A. Every midpoint of two such vertices is outside A. Their degrees are unchanged on omitting A. Every remaining carrier has one of the nonsaturated private shapes required there. Exactly the same proof applies to a subset of old vertices, keeping the original carriers and full private lists. It charges shortfalls against 3s−5 for each nonprivate color to individual carriers.

Before the final triangle charges the contribution per carrier is at least five for a singleton, six on a line, and seven otherwise. At most seven doubled triangles can charge one carrier since they use four distinct vertices apiece and the cap is 31. A singleton receives none. A collinear family receives at most four. Indeed every charge uses a cycle of four old vertices whose four cross-midpoints are on the center line. The two disjoint chords joining vertices on each side are parallel to this line. Distinct charged colors give disjoint chords and the [parallel-chord bound](../proof/weighted/parallel.md) permits only nine. Each charge costs one third. Consequently every carrier contributes at least 14/3, so

    31m ≥ 3N − 5·27 + (14/3)m.

Thus m≥6 and U≥105 once the exterior price inequality is established.

## The binary surplus

Use the [tetrahedron lemma](../proof/AB/PAYMENT.md), including its finite six-conflict test. The four binary colors of the sites are distinct, and none is private. For each such color let k be its multiplicity among the tetrahedra counted outside A. We have k≤3. For one occurrence let j be its number of old extensions inside the intersection, counted even on A. The exterior population s satisfies s≤j+3−k with 0≤j≤3 by the same midpoint argument. Taking a subset of the original old vertices cannot increase that population.

In the doubled exterior inequality we can spend the difference between 2p and 11s−36. It is exactly (s−6)². Divide this surplus equally over the k occurrences. Direct substitution gives

    (s−6)²/k ≥ 2(6−2j).

Let e count conflicts and d active centers as in the tetrahedron lemma. The sum of j is at most eight, or four if e=6. Thus at least 16 doubled units are available, or 32 for e=6. For this family set

    w = 4−e,     v = 4−min(e,binom(4−d,2)).

Each old pair centered here needs two doubled units and the reservations contribute 6(w+v). The upper bounds on pair counts for d=0 through 4 are 0,4,6,9,12. After paying the pairs and adding the reservations, at least 4 max(0,−v) doubled surplus units remain in every case. This proves the same inequality 12U≥23N−36·27+26m. In fact every negative tetrahedral credit of magnitude one leaves four additional units. With just four private colors on A the same argument replaces 27 by 28.

## Omitting a further carrier D

Here use the five-color hypothesis on A and U≤112. For all remaining private families other than D and all tetrahedra not touching A or D, let V sum their second credits. We may truncate positive private credits at one and ignore positive pair credits. At least N−31+V residues occur outside both A and D by the [exterior assignment argument](DENSE.md). Contrary to the simpler setting there, some exact-pair credits can be negative. The following calculation includes every such loss.

Each of the m−1 remaining private families is bounded below componentwise by at least one of these rows (colors, truncated credit, doubled price).

    (1,1,26)  (2,0,26)  (3,−1,26)  (4,−2,26)
    (5,−3,30) (5,−4,50) (5,−5,56)

This follows from the [private tables](DENSE.md). In particular a line uses two colors and has positive credit, three colors suffice for the triangle with nonnegative credit, four-site independent lists have credit at least −2, and the more negative possibilities require five colors. Use the first row for every singleton.

Reserve one color and price 26 for D. If the listed rows have l singletons, unused color count K=26−Σc and unused doubled price R=12U−1098−26−Σprice, the negative pair costs total at most

    min(l(l−1), 2 floor(3K/4), floor(R/4)).

Each pair needs two singleton carriers and costs at most two. Four colors are needed per pair and each color occurs at most three times. The last bound uses the surplus just proved. The [exact table](tetra_exterior.py) checks all nondecreasing lists of rows and gives

    12V ≥ 1124−6(m−1)−12U.

[Replay output](tetra_exterior.log). No geometric existence is claimed for a row or a list of rows.

## Both ranks

For a private family on A spanning four real dimensions with at least six members, either the [full rank graph](ISOREFLECT.md) or the [rank-loss test](RANKDROP.md) gives U≤112. Hence 6≤m≤9 and U≥105. In full rank the layer contains at least U−24 exterior residues. At rank loss the [split calculation](SPLIT.md) supplies a layer of size a≥U−34, improved to a≥U−32 for U≥107. In particular the special rows at 103 and 104 in that calculation are unnecessary here.

If no carrier coincides with the layer modulo three, the [incidence bounds](DENSE.md) force 3a≤27m and also 4a≤27m when a≥73. Otherwise some D forces at least 2a−81 residues, giving N−31+V≤U−(2a−81). Neither alternative is possible. For U≤106 one has m≤6 and a≥71. For U≥107 one has m≤9 and a≥75. In the second alternative substitute the lower bound on V and use the same two ranges. [Lean](../lean/TetraStereo/Combinatorics/TernaryJoint.lean) checks this last implication in rank_drop_exclusion for **either** rank, given the stated geometric and numerical inputs.
