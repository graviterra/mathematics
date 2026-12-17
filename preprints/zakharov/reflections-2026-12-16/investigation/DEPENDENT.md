# Five private sites in a proper subspace cannot be the saturation exception

This is a written deduction from the palette, localization and cap hypotheses
of REDUCTION121.md and REFINED.md. Retain their hypotheses on exact pairs.
Let A be the single potentially saturated carrier and suppose that its entire
private family Q consists of five affinely dependent sites. We exclude this
case. All prices below are F=D+(2−1/M)P. Put I=2c−t+g−E.

All old vertices counted by t and all degree-one vertices in excess colors
counted by E lie in the flat of Q, by reflection and the three midpoint
identities. They are distinct. Thus t+E≤4 in a plane, ≤9 in a three-flat,
in particular I≥2c−4 or I≥2c−9 respectively. If all sites are collinear,
apply the standard collinear estimate, so assume otherwise. At least three
colors occur. Indeed choose a triangle on Q of minimum positive area. Two
same-color corners give a midpoint in Q and a smaller triangle. In a plane
there are at most four colors by reduction in its saturated lattice.

## Global arithmetic to be used below

For nonplanar Q either there is no collinear triple (c=5), or exactly three on
a line and two other sites independent modulo that line (c=4). These follow
from midpoint closure and the three-flat dimension. Thus I≥−1 in all cases.
Hence M≥6. At M=6 at most one of the other five rows can be discounted,
since 178−1+2·9+3>192. Even one is impossible if I≥2, since
178+2+9+4>192. Thus at M=6 it suffices to have F>68, or F>52 if I≥2.
At M=7 there are at most five discounted rows since c≥3 and 6·5+3>32,
so F>47 suffices by 94+5(66+72/7)+47>522. At M≥8 even F≥0 suffices
since the other rows pay at least (M−1)(66+72/M)>522.

## No collinear triple

Here c=5, t≤9 and I≥1. Use FIVEPAY.md's face-block bounds without its
barycentric transport step. Its arrow argument uses only distinct colors,
and its twelve-arrow cap is unnecessary. In particular if e≥7 there is
a single block of five (otherwise at most six internal pairs), and the
caps for t at d=0,1,2,3,4,5 are 9,8,6,6,4,0. At e≤6 the same block
enumeration as private5.py, cutting t at nine, gives ordinary prices.
At e=7,8 use only P≥24(5−e). At e=9,10 one may bound
v≥5−min(e,binom(5−d,2)+r) with r=3,0 respectively. Indeed, if the
neighbor differences at j span the three-flat direction, every incident
edge extends to three independent differences there. THREEFLAT.md
therefore forbids an exact-pair endpoint in that orientation. No private
endpoint is possible. Full-degree vertices always span. With a single
missing edge, at most one of its endpoints fails to span, because the
three common neighbors are noncollinear and determine a unique plane.
This gives at most three exceptional edges. Every other second-palette
split requires both trisections inactive.

Here are lower bounds on 6F at M=6 by d, using the stated t caps,
h≤0,11,20,30,40,50 respectively, and b≥max(0,t−5).
For M≥7 replace 6F by the corresponding D+(2−1/M)P directly.

    e      d=0    d=1    d=2    d=3    d=4    d=5
    8      858    678    708    408    438    858
    9      594    414    741    639    768   1188
    10     330    546    873    771    900   1320

The e=7 estimates improve those at eight. The smallest D+2P in these
rows is 35, attained in the e=10,d=0 relaxation with t=9. This row pays
≥35+120/M, and every other (e,d) row pays ≥53 even at coefficient two.
The only entries ≤6·68 above are e=8,d=3 and e=10,d=0. In the former,
t≤6, E≤1 by the three-flat cap (four degree-one vertices would already
yield ≥5 active midpoints), so I≥3. In the latter, t≤8 gives I≥2
since E=0, and at t=9 some old color repeats so g≥1. Indeed no pair
of these repeated vertices can have a private midpoint since d=0.
Thus I≥2 here too, as required.

## At least four on a line

Only one site is off the line. Its cross-conflicts are impossible, since
each line site r has another same-color site r' two steps away, and
averaging r' with the extension 2q−r gives another off-line private
site. Keep three consecutive line sites and the off-line site q.
Thus P≥24, c=3, t≤4, h≤24+11, b≥max(0,t−3), giving
F≥25+24(2−1/M)≥69. This does not require old endpoints.

## Exactly three on a line, nonplanar

Write Q={−d,0,d,a,b} after translation. The differences d,a,b are
independent. The color of ±d contains no old vertex. Otherwise its
two midpoints with the endpoints are two Q sites differing by d, and
the only options would make the old vertex itself one of ±d.
Thus t old vertices occupy at most three colors and
b_pairs≥max(0,t−3,2t−9). Here b_pairs denotes the b in D.
Each of the two outer sites is forbidden a conflict with either off-line
site by the same translated midpoint test as above. The line costs at
most two splits, leaving only the three pairs among 0,a,b. Thus P≥0.

If 0,a,b are not all interior, they are of mixed status since at least
one site is interior and either interior endpoint makes 0 interior.
Thus at most one of those three pairs can conflict and P≥48. A boundary
off-line site gives h≤24+11+4=39. If instead 0 is on the boundary,
both line endpoints are there, giving h≤12+20. Consequently t≤9 gives
D≥0, enough.

Otherwise every old arrow starts at 0,a or b and so must target an
inactive site. Let l be the number of inactive line sites and k the
number of inactive off-line sites. Then

    t ≤ min(9, l + 2 min(2,l) + 2k),
    h ≤ min(24,11(3−l)) + [20,11,0][k].

Indeed at most l arrows start at zero and aim on-line. Each off-line
source supplies at most two old extensions aimed on-line by the line
cap. An inactive off-line target can receive at most two arrows.
The twelve lower bounds for D by rows l=0,1,2,3 and columns k=0,1,2
are (200,185,185), (120,115,125), (100,105,140), (135,140,195).

## Exactly three on a line, planar, three colors

There are two triples on different lines meeting at a site of Q.
Indeed there must be two distinct same-color pairs, which give triples
by midpoint closure. They cannot produce the same line. The shared
site is the middle of at least one triple. Otherwise the two far ends
have the same parity and force a further midpoint off both lines.
For either triple an old vertex in its endpoint color would give two
midpoints differing by its step. These can only lie on that triple,
since the other two sites are on the transverse line and off the triple.
As before this would make the old vertex itself a private site.
Thus all t old vertices have the remaining color, belonging to a single
site q, which is the common middle or the middle of the triple for
which the shared site is an endpoint. In either case q is interior
by the existence of an interior site and propagation to the middle
along each triple. All t arrows start there and have distinct inactive
targets. No pair across the two lines away from the shared site can
conflict. Indeed one is an outer site of its triple and the translated
midpoint test applies to the transverse line. Hence P≥24, and
h≤min(44,11(5−t)) by the line and two-center bounds. At t=0,…,4
these estimates give D≥65.

## Exactly three on a line, planar, four colors

There is just one repeated pair, the two outer line sites. Denote them
±d and the other two sites p,q, with 0 the middle. If an outer site
conflicts with p then the translated midpoint must be q. Thus unless
q−p=±d there are at most five splits, two on the line and three among
0,p,q. Then F≥420−120−5·44=80. If q=p+d, write coordinates along d,p.
Each off-line site can conflict with at most one outer site, so at most
seven splits are needed. If six or more are possible the corresponding
graph on five sites is connected. Indeed a disconnected graph with six
edges would require a complete four, impossible since the two outer
sites cannot conflict with one another (±3d would force ±2d private),
and each outer site has at most two neighbors. Hence all sites are
interior and all old arrows must target inactive sites.

For six splits, t=4 gives at least one inactive site, h≤40, D≥100.
For t≤3, h≤44 and D≥110. Thus F≥100−24(2−1/M). At equality of the
uniform lower estimate 52 at coefficient two remember I≥4 and M is
finite. For seven splits, every target receives at most two old arrows.
Here are details. At target 0 only p,q can give old extensions.
At target −d the source d would force −3d, already excluded. Of the
three others, the extension −2d−p from p cannot be extreme together
with −3d−p from q because the opposing allowed outer conflict with q
also supplies d−p. The same count holds at d by an affine reflection
if applicable, or directly: the extensions from p,q are 2d−p,d−p;
the former precludes extremality of the latter in the presence of
−2d−p. At target p the source d would give 2p−d, whose midpoint
with −d is p−d, impossible. The extension 2p+d from −d lies between
2p and 2p+2d supplied by the two middle conflicts. The other two
sources give at most two old vertices. At target q the same reasoning
excludes −d (midpoint with d) and d (extension 2p+d). Consequently
t=4 gives at most three active sites and h≤30, D≥150. For t=3
we likewise have h≤30. For t=2 use h≤40, and otherwise h≤44.
Therefore F≥150−48(2−1/M), exceeding 52 at six and 47 at seven.
This exhausts dependent five-site families.
