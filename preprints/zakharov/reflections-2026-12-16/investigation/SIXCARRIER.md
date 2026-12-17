# Six carriers are insufficient without restrictions on exact-pair pricing

Use the localization, old row independence and flat cap hypotheses in REDUCTION121.md. At 121 vertices, suppose every private family has one of the following shapes:

* at most five points,
* a line and at most one extra point,
* six points with no three collinear in a three-flat.

Allow at most one six-point case of the last kind. No hypothesis is required on exact-pair pricing or on the number of exact-pair families. Then there must be at least seven carriers.

## Degree two

A fixed degree-two old vertex x has pattern AB. The midpoints with all its same-color partners are private on A, private on B or exact AB. These midpoints are an affine copy of a subset of old points, so they have no collinear triples and at most four in any plane. At most five can be exact AB by THREEFLAT.md (six would contain four on a line or all six on a plane). In particular, even a line of arbitrary length with one extra private site supplies at most three. There are at most 6+5+5=16 partners, hence a color of size at least eighteen has every degree at least three.

For each remaining (nonprivate) binary color of s old vertices let D denote its total incidence count. Seek the inequality

    15 D ≥ 32s − 34.

This holds at s≤2, at s≥18 and for 3≤s≤17 with no degree-one vertex. For 3≤s≤17 with r≥1 degree-one vertices, those r have the same unique carrier A. Every vertex in this color belongs to A and at most seven vertices are possible by fixing one degree-one vertex. The loss against the displayed inequality is at most

    max(0,15r+2s−34).

Only r≥2 costs anything. Those groups are charged to A. All s old vertices of the group belong to the affine span of the private family on A. To see this, any three including two degree-one vertices have all three pair midpoints private, hence the three old vertices are recovered by adding two midpoints and subtracting the third. In particular for s=3, the group is determined by a triangle of private sites and costs at most seventeen.

## Local price

Use c private colors on A with t old vertices in them, and g excess over t in their total incident degree. All these t old vertices also lie in the affine span of the private sites by reflection. Let L be the sum of the above losses charged to A. We prove

    34c − 17t + 15g − L ≥ 17.

Every charged group costs at most 17s since r≤s. On a line c≥2 unless there is a single site, t≤2 and no group occurs. For the single site t=0. In a plane with at least three noncollinear private sites, there are at least three colors by midpoint closure applied to a minimum-area triangle. Thus t plus the sizes of all charged groups is at most four, which suffices. In a three-flat with at least five colors the analogous bound nine suffices. This includes the possible special six-site case.

In a three-flat with four colors there are either four independent sites, or five with a collinear triple and two others independent modulo its line. The four independent sites have different colors. For five, write the sites as −d,0,d,a,b with d,a,b independent. The two outer sites have a common color. No old vertex has that color, since bisecting it with both outer sites would give two private sites displaced by d, which forces the old point to be one of the outer sites. In either case every occupied private color has a unique representing site q among the four or three available. Every matching vertex is 2p−q with p another private site.

If a matching vertex has degree one, its midpoint with any other matching vertex in the same color must be private. That midpoint is p+p'−q with p≠p'. For four independent sites it cannot be private. For five the only possibility is q=0 and p,p' the opposite outer sites, by independence of d,a,b. Thus in both cases at most four old vertices in private colors have degree one. Consequently g≥max(0,t−4).

At s≥4 an r≥3 group has at least 5 distinct private midpoints from four old vertices (only crossing diagonals may give equality). Equality five requires an old parallelogram, hence all five private sites on its plane, impossible here. Thus r≤2, s≤6, and each such group costs at most eight. At s=3 the loss is at most seventeen. In total L≤17 floor((9−t)/3). The minimum of 136−17t+15 max(0,t−4)−17 floor((9−t)/3) for 0≤t≤9 exceeds 17.

## Five independent private sites

Each occupied color has one private representative. If the number of singleton private colors is u, then g≥t−u, since two matching old vertices would have midpoint p+p'−q outside the private list, as above. Any charged group with s≥4 and r≥2 would give a collinear triple or a parallelogram of private midpoints, impossible. Indeed take a,b of degree one and c,d distinct among the remaining vertices. The four cross-midpoints form a parallelogram if distinct, and otherwise the three distinct cross-midpoints are collinear. Thus all charged groups are triangles. Let G be their number.

Each of the t reflected extensions belongs to three of the five three-flats on four private sites. Each charged triangle supplies its three old vertices in at least two such flats. Distinct groups and private colors are disjoint. The three-flat cap yields 3t+6G≤45. If u=5 then t=5. Not all five sites can be active (old midpoints), since every site would have an outgoing arrow q to p with 2p−q old. Between active sites each arrow strictly increases the minimal face, as in REFINED.md. Thus G≤4 in that case. In every case

    34c − 17t + 15g − L ≥ 170 − 2t − 15u − 17G ≥ 17.

For the last inequality use u≤min(t,4) unless u=5, and G≤floor((15−t)/2). At t=5 either u=5 and G≤4, or u≤3 because a nonsingleton color takes at least two vertices. This is just an integer count.

## Contradiction

There are 32 colors and the old incidence total is at most 32M. Summing the displayed inequalities gives

    480 M ≥ 32·121 − 34·32 + 17M = 2784 + 17M.

At M=6 the right side is 2886, above the allowed 2880. Hence M≥7.
