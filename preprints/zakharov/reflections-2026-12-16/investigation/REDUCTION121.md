# A necessary obstruction at 121

**Written conditional reduction.** Assume the earlier interpolation, support, flat and palette inputs of proof/BOUND121.md at an attempted 121 labels, and the local arguments in THREEFLAT.md, FOURPAY.md and FIVEPAY.md. Then at least one of the following must occur.

1. A single private family spans the entire five-dimensional quartic quotient.
2. Some exact AB family has at least four sites, is noncollinear and falls outside the original tetrahedral payment hypotheses.

For the second alternative one may take the original tetrahedral payment hypotheses to mean exactly four affinely independent sites with one private site on each side. Thus the reduction applies, in particular, when every exact pair family has at most three sites or is collinear. This does not prove the unrestricted bound of 120. It allows a sharp five-dimensional saturation, or a new shared-marker geometry.

## Proof

Assume neither obstruction occurs. Every private family adds at most four quartic dimensions locally. Apply proof/FIVE.md on each such family. There are only the following possibilities.

* At most three sites, or entirely collinear. The ordinary rows in proof/BOUND121.md apply unchanged. For the wholly collinear case use the parallel-chord estimate, which does not require old endpoints on that line in advance.
* Exactly four. Apply FOURPAY.md.
* Four or more on an old chord and exactly one off it. This uses c=3 colors and t≤4 old vertices in those colors. The off-line argument of proof/FIVE.md excludes cross-conflicts, leaving P≥24 after at most two splits on the chord. The two old ends force the on-line pairs to form a matching by the plane cap, so h≤16+11=27. Thus D≥315−120+5−135=65, enough for both ordinary inequalities.
* Five affinely independent sites. Apply FIVEPAY.md, without either saturation case. Only the residual row e=8, t≥11, d=0 might be cheaper than ordinary. Call it a discounted row.
* Five sites in a three-flat containing no old vertex, with every four independent. Here t=0. The palette bounds of FIVEPAY.md still apply because the seven-site test needs only four independent sites at a time. The arithmetic table there applies at t=0, with no use of the transport argument or the five-site arrow classification.

## Six or more carriers

Write M for the number of carriers. A remaining color with s old vertices contributes at least 2s−2 incidences, less the excess of degree-one vertices over two when positive, as in proof/BOUND121.md. Each such excess occurs on a single carrier because the midpoint of any two distinct degree-one vertices in one color forces their unique carriers to agree. Count this excess on that carrier. Let E be its total there across remaining colors. If the t private-color old vertices supply t+g incidences, the incidence bound is

    32M ≥ 2·121 − 64 + sum (2c−t+g−E).

We show that every summand is at least −3 and each discounted one at least 9.

A collinear family has no excess because three old vertices supply three noncollinear midpoints. In a plane containing the private sites, the t matching old vertices and the old vertices of every excess triangle lie on the plane. This follows from reflection or from the three midpoint identities. If any excess occurs, all the degree-one vertices of that color are in the plane and there are at most four in total, so E≤2. With at least two colors and t≤4 this suffices. The single site has t=E=0. In a three-flat the corresponding total is at most nine. For the four-site case, four degree-one vertices of one color would give at least five private sites. Thus E≤3. For the five-site case with no old vertices in the three-flat we have E=0.

Consider the independent five-site family. The midpoints from four degree-one vertices would have to give at least five distinct sites, but they belong to a three-flat and all five sites are independent. Thus E counts colors with three such vertices. Each triangle of three private midpoints determines those old vertices uniquely and there are at most ten triangles. Each old vertex of a private color is uniquely 2q_i−q_j for some i≠j, of color j. Any two in color j give midpoint q_i+q_k−q_j, which is not private by independence. Consequently every old vertex in a nonsingleton private color has at least two incidences. Let s_1 be the number of singleton private colors. Then

    2c−t+g−E ≥ 10−s_1−E.

For s_1≤3 use E≤10, and for s_1=4 use E≤floor((32−4)/3)=9. For s_1=5 there are exactly five old directed extensions. Within each triple of sites supporting an excess triangle there can be at most one such extension, since the three triangle vertices and the extensions are distinct old points of the same plane. Each of the five directed extensions occurs in three triples. In a triple without an excess triangle there are at most three extensions, since each source j has exactly one old extension. Thus 15≤E+3(10−E), giving E≤7.

On the discounted row E=0 because d=0. Moreover the proof of the order-three projection in FIVEPAY.md for t≥9 concerns just the nonzero site classes and the arrow graph. It uses no integrality of barycentric coordinates. All sites are interior because the graph of e=8 conflict edges is connected. Thus eleven or more arrows are among the twelve directed cross-pairs of a 2+3 split. Each source has at least two potential targets, so at most one source color is a singleton. This gives 10−s_1−E≥9.

The general lower bound 32M≥178−3M gives M≥6. At M=6 three or more discounted rows would give 192≥178+3·9−3·3=196. Thus at most two rows are discounted at M=6.

## Prices

Use exactly the two palettes of proof/BOUND121.md. Ordinary exact pairs use their existing payment bounds and tetrahedral pairs their existing binary surplus, with the same one-private-site hypotheses. These bounds use M≥6. The old pair tangent now gives 6·121−21·32=54. The total budget gives 24(243−242+32)=792. The analogue of its inequality (1) is therefore

    sum (MD+(2M−1)P) ≤ (792−5·54)M = 522M.

Each ordinary contribution is at least 94M. Each discounted contribution is at least 468+66(M−6)=66M+72. At M=6 the minimum lower bound after division by M is 4·94+2·78=532. At M≥7 even allowing all rows to be discounted gives 66M+72≥534. Both contradict 522.

## Remaining geometric cases

The first obstruction occurs on at most one carrier by the existing two-carrier argument. It requires at least five private sites. The second obstruction has the six-site restriction of THREEFLAT.md. Neither is eliminated here. No global claim below 121 is made.
