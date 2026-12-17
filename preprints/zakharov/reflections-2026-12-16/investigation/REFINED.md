# Removing the independent five-site saturation from REDUCTION121.md

Continue under its exact-pair payment hypothesis. Even the one possible saturated private family cannot give a 121-point example if it has exactly five affinely independent sites.

First improve every incidence summand 2c−t+g−E in that proof to at least one, including the possible independent five-site saturation. For sites in a plane, t+E≤4, enough for c≥3. The smaller families are singletons or collinear, with the stronger conclusion immediate. For four independent sites, each occupied singleton private color costs at most one and all repeated private colors contribute degree at least two per vertex by the same midpoint argument as for five. Thus 2c−t+g−E≥8−4−3=1. For five on a three-flat with no old vertices there is nothing to subtract.

For an independent five, keep the notation E for the excess triangles and s_1 for singleton private colors. If the number of active sites d is at most four, E≤binom(4,3)=4 and hence 10−s_1−E≥1, since each triangle uses three active sites. If all are active, an old arrow from i to j strictly increases the minimal face. Indeed q_j is between q_i and the old extension. Equality of the minimal faces is impossible since q_i would be an integral affine expression there, using the two old vertices giving the midpoint q_j and subtracting the extension. The directed graph has no cycle. In particular s_1≤4, since otherwise every site would have an outgoing old arrow.

Count old vertices on the five three-flats of four sites each. Each arrow is in three such flats, and each triangle contributes three old vertices on each of two such flats. These old vertices are distinct by affine independence and their coordinate formulas in REDUCTION121.md. Therefore 3t+6E≤45 by the cap nine. Thus s_1+E≤s_1+floor((15−s_1)/2)≤9, as required.

At M=6 there can be at most one discounted row by 178+2·9+4>192. At M=7,8 the binary color bound alone restricts their number when the saturated family is present.

For the saturated family, if outside the saturation tests of FIVEPAY.md, simply apply the existing discounted or ordinary pricing. If inside these tests but t≤8, the table and its calculation give D+(2−1/M)P≥60. Here e=10 and either d=0 or d=1, and the worst case is d=0,t=8, giving 60+120/M. With M=6 this yields at least 4·94+78+80=534. With M=7 there are at most five discounted rows among the six others since 7·5>32 colors. Thus the minimum is at least 94+5(66+72/7)+60>522. With M≥8 it is at least 66(M−1)+60+72(M−1)/M>522.

It remains that e≥9 and t≥9. All sites are inactive by the order-three split, E=0, and the split into two and three groups means each source has at least two potential arrows of a total of twelve. At most three are missing. Hence at most three singleton colors occur, giving incidence contribution at least seven. Moreover the carrier has at most 25 old vertices, or 21 at e=10, by FIVEPAY.md. Thus at M=6 the capacity is at most 185, less than 178+5+7. At M=7 the capacity is at most 217, or 213 at e=10. With four or more discounted rows the demand is at least 178+7+4·9+2=223. Thus there are at most three discounted rows.

In the palette budget, averaging the actual sizes of the M carriers costs at most 32−7/M instead of 32, or 32−11/M when e=10. Accordingly the right side after dividing by M is at most 522−24·7/M, or 522−24·11/M respectively. For M=7 and e=10 the left side is at least

    3·94+3·(66+72/7)−30+120/7 = 498 > 522−24·11/7

by the worst allowed saturated price. For e=9 the last price improves to at least 210−96·(2−1/7), since t≤12, d=0 and P≥−96. This is strictly more than enough against 522−24·7/7. For M=8 there are at most five discounted rows among the seven others, by the binary color count. The left side is at least 2·94+5·75−30>522. For M≥9 even 66(M−1)−30+72(M−1)/M>522 suffices.

Consequently, under the ordinary and tetrahedral exact-pair assumptions a private saturation must have five affinely dependent sites or at least six sites. For five with no collinear triple contained in a three-flat but every four independent, the same regular prices apply whenever t=0. This last observation does not exhaust the remaining cases.
