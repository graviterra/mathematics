# Restrictions on occupied sites without localization

[Stabilization](README.md) · [The four population patterns](translated.md#precisely-what-is-left-by-these-tests) · [The deficit inequality](balance.md#a-deficit-inequality-with-no-localization-assumption)

Consider an [admissible algebraic array](README.md#what-must-be-proved) with a rational projection and two free coordinates. Write $n(v)$ for the number of labels above a projected site $v$. This is at most four, and a site with four labels is called full. The restrictions on admissible arrays below need no localization, dimension or affine independence assumption. A separate [size argument](#changing-populations-at-private-singleton-corners) uses localization.

## A full site as a prescribed mean

**Theorem.** Suppose $q$ is full and
$$
m q=v_1+\cdots+v_m
$$
where the $v_i$ are occupied sites different from $q$, counted with repetitions. Then the following patterns are impossible, with every unlisted summand full.

* One pair.
* Two triples, possibly over the same site.
* One pair and one triple.

In particular if every summand has at least two labels, then
$$
\sum_{i=1}^m(4-n(v_i))\ge 3 .
$$
If equality holds there must be three triples. Here the previously known [deficit inequality](balance.md#a-deficit-inequality-with-no-localization-assumption) handles deficits zero and one. A singleton of weight one and otherwise full summands is possible, as in the [segment construction](translated.md#every-localized-center-on-a-segment).

**The idea.** Use $p-m$ copies at the center and one at each of the other $m$ slots. This leaves just a fixed polynomial in the coefficient test over the prime field. The missing coefficients then vanish in characteristic zero. For the last two patterns, real roots preclude those vanishings.

### Reduction to a real calculation

The first pattern is immediate. The above counts give a projected zero sum modulo every sufficiently large split prime $p$. The $p-1$ full slots and one pair can realize any target in the two free coordinates by the [planar sum theorem](https://github.com/graviterra/mathematics/blob/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/reflections-2026-12-16/plane/README.md#two-directions-with-arbitrary-shapes). No three heights in any one full slot are collinear, by the [three-label argument](fibers.md#the-binary-reading), and this persists at all the primes used. The resulting mixed zero sum contradicts [reduction](replacement.md#reduction-and-the-two-label-case).

For the last two patterns combine repeated sites to give weights $b_v$. These may be assumed primitive. The only other possibility is two copies of the same triple with every weight even. Dividing the weights by two gives deficit one, already impossible.

Replace the distinct sites other than $q$ by formal simplex vertices and $q$ by their prescribed mean, keeping all the heights. This preserves admissibility because every original projected row is a rational linear combination of the new ones, also on every restriction. In particular the original rational rows remain available. The support is active, by mixing the vertex representation of $q$ with the center itself and using a center label on the signed side. It has two further independent rows because the center spans the height plane. At least one of the two extra row dimensions must be rational by activity and admissibility.

Deficiency one is excluded by [the endpoint argument](translated.md#what-deficiency-one-can-still-allow), which only needs this one simplex and this one representation, even if other projected means are possible. For clarity, the extra rational row is normalized so the two center levels are zero and one, each with two labels. The weighted corner ranges sum to at most $m$. If every range is positive, all are one, and both endpoints are attained. Across the endpoints the two exceptional slots supply at most three singleton extrema in total. The [one-coordinate inequality](replacement.md#an-elementary-restriction-with-one-free-coordinate) requires four. If the pair has constant reading, the sum of the ranges is either $m-1$ or $m$. In the first case an attained endpoint has at most one singleton, and needs two. In the second case one other slot has range two. It supplies at most two singleton extrema, the triple at most one more if distinct, and the constant pair none. Again four are required.

Thus the support has deficiency zero. Choose two rational rows completing the projection by a common invertible linear change of the heights plus affine functions of the projection. We now have a rational admissible array. Each full site gives a hollow quadrilateral, hence a trapezoid, possibly a parallelogram, by the [diagonal argument](replacement.md#which-shapes-need-this-test).

### Two adjacent central coefficients

Weight a quadruple by a nonzero affine dependence $\lambda$ and write its leading moment as
$$
Q(X,Y)=\tfrac12\sum_{a}\lambda_a(a_1 X+a_2Y)^2.
$$
It splits into two independent linear factors over $\mathbb Q$. Indeed after a rational affine change the quadruple has points $(0,0),(0,1),(1,0),(1,r)$ with $r\ne0$, and weights $r,-r,-1,1$ give
$$
Q=rY\big(X+(r-1)Y/2\big).
$$
Translation has no effect and an invertible linear change acts by substitution. Choose common rational coordinates and scale the dependence so that the center gives $XY$.

Of the two exceptional slots designate one triple as the last slot. On the other use any two points with weights $1,-1$, giving a fixed nonzero linear form $L$. On the last triple we can choose mass-zero weights with arbitrary linear first moment, since the three points are noncollinear. In particular use $X$ and $Y$ in turn.

At every sufficiently large prime take $p-m$ copies of the center and the prescribed $m$ other slots. They sum to zero in the projection. The target zero must be missing in the height plane. The total order of the chosen weights is $2(p-2)+2=2(p-1)$. By the [coefficient test](https://github.com/graviterra/mathematics/blob/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/reflections-2026-12-16/plane/README.md#the-coefficient-test), the central coefficient of
$$
(XY)^{p-m} \left(\prod_{i=1}^{m-2}Q_i(X,Y)\right)L(X,Y)\cdot (X\text{ or }Y)
$$
vanishes modulo $p$ in each case. Here the product uses exactly the other full slots. Equivalently the fixed rational polynomial
$$
F(z)=L(z,1)\prod_{i=1}^{m-2}Q_i(z,1)
$$
satisfies
$$
[z^{m-2}]F=[z^{m-1}]F=0,
$$
first modulo infinitely many primes and hence over $\mathbb Q$.

Put $k=m-2$. Every $Q_i(z,1)$ has degree at least one and order at zero at most one, so $\deg F\ge k$ and $\operatorname{ord}_0 F\le k+1$. All roots are real. The two vanishings would give a multiple root at zero of the nonzero $F^{(k)}$. For a real-rooted polynomial, each multiple root of its derivative is inherited from a root of multiplicity one greater. Indeed the inherited roots and one root strictly between each two consecutive distinct roots already exhaust the degree of the derivative by Rolle's theorem. Iterating gives $\operatorname{ord}_0 F\ge k+2$, impossible. This proves the theorem. $\square$

The use of real roots takes place only after passage to a rational basis on the lifted simplex. A collection of arbitrary algebraic height differences need not have this property in a common frame. For the membership tests in [the translated construction](translated.md), the remaining profiles after this theorem are a triple center with one pair of weight one, or a full center with a singleton of weight one, with the other corners full in both cases. The [separate geometric exclusion](pair.md) handles the triple center.

## Translates of the hull of full sites

Let $F$ be any nonempty set of full sites, let $P=\operatorname{conv}F$ and put
$$
\Lambda=\sum_{v,w\in F}\mathbb Z(v-w).
$$
For a site $x\notin F$ we have the following restrictions.
$$
\begin{aligned}
n(x)\ge2&\quad\Longrightarrow\quad x\notin\operatorname{relint} P+\Lambda,\\
n(x)\ge1&\quad\Longrightarrow\quad x\notin\operatorname{relint} P+2\Lambda.
\end{aligned}
$$
The statements hold in every projection dimension. In particular the second one includes the [full-site hull exclusion](full.md), by allowing subsets of $F$. The relative interior is important. For instance the projection with populations $4,4,1$ at $0,1,2$ is possible by [the segment construction](translated.md#every-localized-center-on-a-segment). Its singleton lies in $P+2\Lambda$ for $F=\{0,1\}$.

### The precise criterion for one exceptional slot

Here is a stronger version of the first assertion which also works on faces. If $n(x)\ge2$ there cannot be rational $\lambda_v\ge0$ and integers $d_v$ satisfying
$$
\sum_{v\in F}\lambda_v=1,\qquad \sum_{v\in F}d_v=0,\qquad
w=\sum_{v\in F}\lambda_v v=x+\sum_{v\in F}d_v v,\qquad
\lambda_v=0\ \Longrightarrow\ d_v\ge0. \tag{1}
$$
Indeed choose arbitrarily large good split primes $p$ congruent to one modulo a common denominator of the $\lambda_v$. Set
$$
k_v=(p-1)\lambda_v+d_v .
$$
These are nonnegative integers of sum $p-1$ with
$$
x+\sum_v k_v v=pw.
$$
One choice from the site $x$ and $k_v$ choices from each full site now give a projected zero sum. If $n(x)\ge2$, the planar sum theorem lifts it, impossible. The first assertion follows by writing a point of the relative interior as a convex combination with every coefficient positive. One obtains rational coefficients by rational feasibility, since the point here is rational. For example one may mix a small amount of the uniform combination into a representation of a nearby point.

Criterion (1) is exact for the existence of these projected sums along an appropriate progression, independently of the heights. To see this, clear denominators of $F$ and $x$ first. For any such sum let
$$
w_p=\frac{x+\sum_v k_vv}{p}.
$$
This is an integer point of the bounded set $\operatorname{conv}(F\cup\{x\})$. Its distance to $P$ is $O(1/p)$, so for sufficiently large $p$ it belongs to $P$. For each of the finitely many integer points of $P$, fix a rational convex representation on $F$ positive exactly on the sites of the smallest face containing that point. Choose a common denominator $D$ for all these representations. If $p\equiv1\bmod D$, subtract $(p-1)\lambda_v$ from the given $k_v$ using the fixed representation of $w_p$. The resulting integers $d_v$ satisfy (1).

Conversely any witness to (1) can use the fixed representation of its point $w$. Indeed $w$ is integral after clearing denominators, and the fixed representation only enlarges the positive support. Thus (1) is equivalent to the existence of such projected sums for every sufficiently large prime $p\equiv1\bmod D$, or even for infinitely many of them. This is a finite test by integer linear feasibility for each candidate $w$.

### Even corrections also exclude singletons in the relative interior

Suppose $x\in\operatorname{relint}P+2\Lambda$. In (1) use all $\lambda_v>0$ and even integers $d_v$. Take $p$ congruent to one modulo twice a common denominator, as well as split in a fixed number field for the data. Thus all the $k_v$ are even and each grows linearly with $p$.

Each four-point height set is a trapezoid over the algebraic field. Indeed the rational rows on these four labels, including constants, have dimension at least two by admissibility and at most three. In dimension three one changes coordinates to a rational hollow quadrilateral and applies the [diagonal argument](replacement.md#which-shapes-need-this-test). In dimension two, normalize the nonconstant rational row to integral values whose differences generate $\mathbb Z$. Its entire open range is attained by strictly positive averages. The range therefore has length one, and each of the two levels has two labels by noncollinearity. In either case two parallel segments cover the four labels.

For these counts, the sum of the $p-1$ full height slots covers the entire plane at all sufficiently large good split primes. Here are the details of how the [proof for full sites](full.md) applies to the shifted counts.

* If all sets are parallelograms, the sole possible missing point by the planar sum theorem is the center of reflection of the sum. The center is attained by assigning opposite vertices in pairs of identical slots.
* If some trapezoid has ratio outside $\{\pm1,\pm2,\pm1/2\}$, the [block argument](replacement.md#an-arbitrary-denominator-test-using-a-block-of-choices) applies. The required fixed block is available, and unless all quadratics have a common root, at least one type still supplies linearly many factors of degree two in that chart.
* Otherwise apply the [ratio-two moment argument](replacement.md#the-exceptional-side-ratio-two). To check the count estimates in that argument, every type occurs at least $\epsilon p$ times for some fixed $\epsilon>0$ and all large $p$. With no common root, every multiplicity is at most $p-1-\epsilon p$, since each type has simple roots. The dehomogenized degree is at least $p-1+\epsilon p$ by the same bound at infinity. These estimates give the required linear gap, degree lower bound and multiplicities below $p$ even after a bounded change. All identities there are for a general missing target and use the actual slot counts. The [vertical side elimination](full.md#removing-one-vertical-side-form) then applies verbatim. In the last case the number of parallelogram slots is even, so the [central binomial coefficient](full.md#no-vertical-side-form) is nonzero.

This proves the covering assertion. In particular we can offset a chosen single height over $x$. We obtain a mixed zero sum, contradicting admissibility and proving the second exclusion. $\square$

### A consequence for whole affine spaces

Suppose the full sites contain the vertices of an affine parallelotope of dimension $s$. Every occupied site in its affine span outside those vertices has multiplicity at most one. In fact $p-1$ choices of its vertices can offset **any** point of that span modulo every large prime. In cube coordinates, independently for each coordinate choose the requisite number between zero and $p-1$ of the slots to have value one. The planar sum theorem then excludes an extra site of multiplicity at least two.

More generally start with a single full projected site. Repeat either of the following operations, keeping all newly constructed sites full.

* Add one coordinate and put two distinct lifts above each site, with arbitrary gaps.
* Take a Cartesian product with four coplanar sites, no three collinear, in two new dimensions.

The same exclusion holds throughout the resulting affine span and after invertible rational affine changes. Indeed the property that $p-1$ choices cover all residues passes to the first extension by the one-dimensional choice argument, after fixing the old choices. Each nonzero difference enlarges a proper sumset by at least one. It passes to the second by the [equal-summand planar theorem](https://github.com/graviterra/mathematics/blob/d1b8a0c648438905060138503262a012a311c7a7/preprints/zakharov/reflections-2026-12-16/plane/README.md#why-equal-summands-cover-every-point). Thus, for example, in projection dimension four a family of sixteen full sites of this form forces every other site to be a singleton. The result gives no general bound on the number of such singletons.

## A singleton opposite a full trapezoid

**Theorem.** Suppose $m q=v_0+\sum_{i=1}^{m-1}v_i$ where $q$ is full, $v_0$ is a singleton and $v_i$ for $i\ge1$ are other full sites. Count repetitions throughout. Suppose the four heights above $q$ do not form a parallelogram. Then **an odd number of the $m-1$ full summands form parallelograms**.

In particular for an overlapping family of such localized singleton profiles, the [parity equations](singleton.md#a-parity-test-with-two-shapes) have the simultaneous solution which marks exactly the parallelograms in the original array. The necessity assertion itself needs no localization. Parallelogram status is invariant under a common invertible height change and under individual site translations.

### Two endpoint facts

Use the formal simplex replacement above. Every full site, considered on its own, has two parallel segments covering its labels, as shown in the [proof for even corrections](#even-corrections-also-exclude-singletons-in-the-relative-interior). In particular if a reading on a full site has populations $1,2,1$ at three consecutive levels, the site is a parallelogram. The parallel segments cannot match the two middle points to each other, and the remaining possible matchings give equal steps in the reading.

Suppose an additional rational reading puts the center into two pairs on levels zero and one. At each endpoint attained by a corner mean, keep its two center labels and that endpoint's labels at every corner. Only one free coordinate remains on this restriction since the first reading is affine in the projection there. In particular the one-dimensional [interval argument](replacement.md#an-elementary-restriction-with-one-free-coordinate) applies. Here are two consequences.

1. At least two corner slots at the endpoint must be singletons. In coordinates along that level, each within-corner difference is an integer multiple of the center difference. To see the latter, normalize the signed group to $\mathbb Z$ in the interval argument. The two distinct center readings become consecutive integers. Thus the assertion is intrinsic to the common line of differences, including for algebraic coordinates.
2. In rational horizontal coordinates with center pair $0,c$ for $c>0$, every horizontal sum obtained by taking one endpoint choice from each of the $m$ slots is a multiple of $c$ in $[c,(m-1)c]$. Indeed these sums belong to the signed group by adding $1-m$ copies of the zero center label. Both extrema must lie strictly between $0$ and $mc$, since equality with a center label is forbidden. In particular with exactly two singleton slots, every other pair has length exactly $c$ by comparing their total span to $(m-2)c$. The same equality of differences up to sign holds in algebraic coordinates by using the normalized rational reading on this level.

If all corner reading differences are integral, and the minimum and maximum corner sums are integers in $[0,m]$, every full slot has range at least one. Here we assume the reading is a nonzero height functional plus a function of the projection. If all $m-1$ full slots have range one, one endpoint is attained and has only a single singleton slot, impossible. So exactly one full slot has range two and all others have range one. Both endpoints are attained. The range-two slot must supply a singleton at both ends and is therefore a parallelogram by the first paragraph. Every other full slot has two pairs with respective differences matching the two center pairs up to signs by fact 2. Since the center is not a parallelogram, none of these other slots is a parallelogram.

This proves the odd count in that case. In particular it settles deficiency one, since [the normalized reading in this case](translated.md#what-deficiency-one-can-still-allow) has exactly these properties.

### The center supplies almost all slots

In deficiency zero use common rational height coordinates and put the center at
$$
(0,0),\quad(a,0),\quad(0,1),\quad(b,1),
\qquad 1\le a<b,\qquad \gcd(a,b)=1
$$
by a rational affine change. Consider **any** sum $(X,Y)$ of the $m$ prescribed corner choices. For fixed positive integer $k$ use $k$ copies of these choices and $p-km$ center slots. The projection gives zero modulo $p$. If $i$ of the center choices are on the upper row, the necessary vertical condition is $i\equiv-kY\bmod p$, and the horizontal corrections available are
$$
a\{0,\ldots,p-km-i\}+b\{0,\ldots,i\}. \tag{2}
$$
Here and below $p$ can be arbitrarily large with all fixed denominators invertible. Covering the whole prime field in (2) with a feasible $i$ would give a forbidden mixed zero sum.

For nonnegative $s,t$ with $s\ge b-1$ and $t\ge a-1$, the integer sum $a\{0,\ldots,s\}+b\{0,\ldots,t\}$ contains every integer between $b(a-1)$ and $as+bt-b(a-1)$. Indeed group the second indices by residue modulo $a$. In each residue class the first indices fill adjacent intervals with step $a$, since $s\ge b-1$. The first second index is at most $a-1$ and the last at least $t-a+1$. Coprimality gives every residue.

It follows that $Y$ is integral. Otherwise take $k=1$. Both $i$ and $p-m-i$ grow at least linearly with $p$ for the representative $0\le i<p$ of $-Y$ modulo $p$. This follows immediately by clearing the fixed nontrivial denominator of $Y$ in lowest terms. The interval in (2) would have length greater than $p$ for all large $p$ because $b>a\ge1$. In particular every within-corner vertical difference is integral.

Also $Y\le m$. If $Y>m$, take $k$ so large that $k(Y-m)\ge b-1$ and use $i=p-kY$. The upper row now has $p-O(1)$ slots, and $b\ge2$ gives the same contradiction. If $a\ge2$, the symmetric argument with $i=-kY$ excludes $Y<0$, choosing $k$ so $-kY\ge a-1$. The endpoint facts therefore finish the proof unless $a=1$ and the minimum vertical sum equals $-h$ with $h\ge1$.

### The only extension past the short row

For any corner sum with $Y=-j\le0$, take $k=1$ and $i=j$. The attainable horizontal corrections include the entire integer interval $[0,p-m+(b-1)j]$ by the unit steps. Thus
$$
X\in\mathbb Z,\qquad 1\le X\le m-1-(b-1)j. \tag{3}
$$
Indeed a fixed noninteger rational $-X$ has representative bounded away from both ends by a positive fraction of $p$. For integral $X$ the missing residues give exactly (3).

Let $t$ count full slots of vertical range at least two. Every other full slot has two points at its minimum, with integer horizontal gap at least one by (3) at $j=h$. The total horizontal span at that level and the total vertical span give
$$
m-1-t\le m-2-(b-1)h,\qquad m-1+t\le m+h .
$$
Consequently $b=2$, $t=h+1$, and both inequalities are equalities. The maximum vertical sum is $m$. Every slot of larger range has range exactly two with a singleton at its minimum. Each of the $u=m-1-t$ range-one slots has a unit pair there.

For bookkeeping subtract the lower left minimum from each full slot, retaining the collective offset including the singleton. It is $(1,-h)$ by equality in (3). For $0\le r\le h$ the horizontal sums with vertical sum $-h+r$ are integers in $[1,1+u+r]$. Hence the upper pair of each range-one slot has integer abscissas in $[0,2]$, by raising just that slot and allowing arbitrary choices at the other $u-1$ lower pairs. By fact 1 at the upper endpoint the pair is exactly $0,2$. Each range-two slot has middle abscissas in $\{0,1\}$ by the same argument with all $u$ lower pairs available.

For $h\ge2$ each range-two slot has upper abscissas in $\{0,1,2\}$ as well. An upper pair would be $0,2$ by fact 1 and give three collinear labels with the bottom point and either possible middle point. Thus every range-two slot has a middle pair and is a parallelogram. In the translated coordinates its four points are
$$
(0,0),\quad(0,1),\quad(1,1),\quad(1,2).
$$
Every range-one slot has unequal row lengths and is not a parallelogram. The least horizontal sum on the top level is $1+t$, even by fact 2. Thus exactly $t$ full slots are parallelograms and $t$ is odd, as required.

For $h=1$ there are two range-two slots. At least one has an upper singleton by fact 1 and hence a middle pair. It is the displayed parallelogram. If both have upper singletons, the least horizontal sum at the top is three, violating fact 2. Otherwise exactly two slots including the original singleton supply upper singletons. Fact 2 gives least horizontal sum two and upper pair length two in the remaining range-two slot. The offset and the known parallelogram already contribute two to the least sum. Thus this last upper pair is $0,2$, again impossible by collinearity. This exhausts the cases. $\square$

## A parity obstruction with three parallelogram centers

The simultaneous bit conclusion can fail when the centers are parallelograms. In fact the failure is compatible with a rational hollow lift, already in projection dimension three.

Take four simplex vertices $s,a,b,c$ and the three centers
$$
(s+a+b)/3,\quad (s+b+c)/3,\quad(s+c+a)/3.
$$
Make $s$ a singleton and all six other sites full. This projection is [localized](replacement.md#the-projected-geometry). In a projected comparison, the signed expression gives nonnegative barycentric coordinates in multiples of $1/3$. Thus at most three simplex vertices occur on expanding the positive expression. A comparison over several sites must use at least one center, since the simplex vertices alone are hollow. That center already accounts for three vertices. Hence it is the only center available and all three coordinates must equal $1/3$.

The bit equations require all three pairs among $a,b,c$ to have distinct bits, impossible. The [three-color construction](orientation.md#a-three-color-construction) with three different colors nevertheless gives a rational hollow lift, with parallelograms at the three centers. Indeed each has two pairs on parallel levels with the same unit gap in the second reading. A parallelogram at a corner can play different roles through different linear functionals on the common height plane.

## Changing populations at private singleton corners

There is a size argument that bypasses the need for simultaneous heights on a whole family of overlapping simplices.

**Theorem.** Suppose every mixed-site comparison is [localized](replacement.md#the-projected-geometry) at a four-label center with one singleton corner of weight one and one to three distinct full corners. Suppose each singleton corner belongs to only one simplex. Then there is a rational hollow array of at least the same size in the same ambient dimension. This allows arbitrary overlaps of the full corners and arbitrary weights. It may change the sites and populations. No original admissible lift is needed.

The restriction on the number of full corners holds automatically in dimension six for the full rational projection of dimension four with two free coordinates. Indeed the projected support of each simplex with its center is active and includes every label in its affine span by [maximality and affine extension](fibers.md#consequences-in-projection-dimension-four). More explicitly, any additional label in that span could be added with a small positive weight by subtracting its affine representation from an all-positive one and leaving the signed side unchanged. Localization excludes this. The whole projection is inactive by admissibility since its rows span all global rational rows. Thus the simplex is proper and has at most four corners in total.

### A matching pays for the deleted sites

Make a graph on the simplices, joining two whenever they share a full corner. Temporarily set aside the isolated vertices. Let $c$ be the remaining number of vertices and take a maximum matching $M$ in this induced graph. Its unmatched vertices are independent, and each has a matched neighbor. For a matched edge, its two ends cannot have **distinct** unmatched neighbors at opposite ends, since that would give an augmenting path. At each end the full corner shared with the partner leaves at most two other full corners. If an unmatched neighbor shares the very same corner as the partner, it is adjacent to both ends and is the only unmatched neighbor of this edge. Otherwise each of the two remaining corners at an end can account for at most one unmatched neighbor, since those neighbors are independent. Thus in all cases a matched edge sees at most two unmatched vertices. Consequently
$$
c-2|M|\le2|M|,\qquad |M|\ge c/4 .
$$

For each matched pair delete a shared full corner. For each unmatched simplex delete any one of its full corners. At most $c-|M|$ sites have been deleted. Expand the $c$ private singletons to four labels each. The net change is at least
$$
3c-4(c-|M|)\ge0 .
$$
A mixed-site projected comparison on the new support is a projected comparison on the old sites, by aggregating by site and using one original label per site. All intervened simplices have lost a required corner, so none can support such a comparison. The remaining isolated simplices are pairwise disjoint by privacy and isolation.

### The remaining single simplices

On each isolated simplex some full corner has odd weight. Indeed, if every full weight were even, then $m$ would be odd. With $s$ the singleton and $q$ the center the point
$$
\frac{q+s}{2}
=\frac{m+1}{2}q-\sum_{v\ {\rm full}}\frac{b_v}{2}\,v
$$
would have an integral signed representation. It has a positive representation using the same sites, by expanding part of the mass on $q$ into its corners. Its mean differs from $q$, contradicting localization. Thus mark a single full corner of odd weight, obtaining the [two-shape lift](singleton.md#a-parity-test-with-two-shapes) for that isolated simplex. Give every other site a subset of the unit square according to its new population. This proves the theorem. $\square$

In particular the argument needs no three-coloring, no regularity of the original heights and no parity consistency across overlapping full corners. It does rely on private singleton sites. Expanding a shared singleton may create a new height problem on a different retained simplex, and distinct expanded sites are needed in the size calculation.

### Combining the matching with all other localized populations

Now take an admissible lift with arbitrary [localized](replacement.md#the-projected-geometry) populations. Apply the graph construction only to four-label centers whose corners consist of a weight-one singleton and at most three distinct full sites. Assume **all** centers having a weight-one singleton and otherwise full corners with four labels at the center have this bound on the number of full sites. Require privacy of the singleton at each nonisolated vertex of this graph, including against use at centers outside the graph. The same size conclusion holds under either of the following further assumptions.

1. At every isolated vertex with odd denominator, at least one of its full corners has weight one.
2. Make a second graph on the sites with two labels. Each full center with exactly two pair slots and otherwise full corners gives an edge between its two pair slots. Suppose this multigraph is a forest, so it has no loops or parallel edges either.

**Proof.** Delete the same full corners and expand the same private singletons as before. Any comparison which is still possible on several sites uses a completely untouched simplex, since all its original corners are needed. A site which has lost every such incidence can be filled independently. In particular a newly expanded singleton can be made a square. Keep the prescribed populations of every other undeleted site.

For condition 1 use the [three-color construction](orientation.md#a-three-color-construction) with just two colors for the full corners. At each isolated odd simplex give a single weight-one full corner color two and all its other full corners color one. At each isolated even simplex use color one throughout. These assignments agree because isolated simplices share no full corners. Their singleton assignments coincide even if they are shared. Give every unassigned full corner color one, and use the third coordinate as one of the two choices for each pair site. The [compatibility argument](orientation.md#combining-the-construction-with-other-profiles) retains the binary and translated tests at all other centers. Among the [remaining profiles](translated.md#precisely-what-is-left-by-these-tests), the first, third and fourth are impossible by the [full-center theorem](#a-full-site-as-a-prescribed-mean) and the [triple-center theorem](pair.md).

For condition 2 use instead the [parity construction inside the doubled triangle](singleton.md#a-version-compatible-with-the-doubled-triangle). Impose the full-corner bits on the isolated singleton simplices as in the proof above and choose the remaining full-corner bits arbitrarily. At every edge of the second graph equation (2) of that construction specifies the sum modulo two of the two pair bits. Choose one bit at a root of each tree, then determine the others along edges. The translation test, the [double-center variant](singleton.md#every-center-of-size-at-most-two) and the same impossibility results cover the remaining cases. Indeed a center of size at least three which fails the translation bound must have either one nonfull slot or at most two slots occupied by pairs or triples, since a singleton contributes two units of the bound. The only two-pair case needing a test has a full center. This proves both statements. $\square$

### Odd denominators on a triangular face

For condition 1 an isolated odd simplex with no full corner of weight one requires at least **three** distinct full corners. With one full corner localization forces the segment denominator to be two. For two full corners write their weights as $r,s$ and the singleton weight as one. Put the three corners at $0,e_1,e_2$ respectively with the singleton at zero, so the center is $(r,s)/m$ with $m=1+r+s$.

The lattice generated by these sites contains the standard lattice as a subgroup of index $m$, since $\gcd(r,s,m)=1$. In this lattice the triangle has area $m/2$ and boundary count $1+\gcd(m,r)+\gcd(m,s)$. Indeed the points on each axial edge modulo its endpoints are given by multiples of the center with the other coordinate integral. The third edge is primitive since $r+s=m-1$. The triangle's only interior lattice point is the prescribed center, because each such point has a signed representation and can use all four sites positively. Pick's formula gives
$$
r+s=m-1=\gcd(m,r)+\gcd(m,s).
$$
Hence $r,s$ both divide $m$. For $r\le s$ this implies $s\mid r+1$ and $r\mid s+1$, giving just $(1,1),(1,2),(2,3)$. Only $(1,1)$ yields odd $m$.

## Rationality on the surviving interior translates

Take again a nonempty family $F$ of full sites, $P=\operatorname{conv}F$ and its difference lattice $\Lambda$. Let $x\notin F$ be an occupied site with
$$
w\in\operatorname{relint}P,\qquad w=x+\sum_{v\in F}d_vv,\qquad
d_v\in\mathbb Z,\quad\sum_{v\in F}d_v=0.
$$
Thus $x$ is a singleton by the [translate criterion](#translates-of-the-hull-of-full-sites).

**Proposition.** The restriction to $F$ and $x$ has deficiency zero. In particular if every mixed-site comparison is contained in some such restriction, the original array admits rational descent. There is no independence or bound on overlaps in this assertion.

**Proof.** The point $x$ belongs to the affine span of $F$. Every strictly positive representation of $w$ on $F$ can be perturbed to give a small positive weight to $x$, by subtracting its affine representation from the old coefficients. The support is therefore active, and its deficiency is at most one.

If it is one, take the extra rational-valued reading $r$ on this entire support. Normalize so that the image under $r$ of the integral relations of the projection is exactly $\mathbb Z$, as in the [binary proof](fibers.md#the-binary-reading). The signed readings over $w$ are a coset of $\mathbb Z$. For any strictly positive weights on all sites giving $w$, the open interval between the weighted minima and maxima of the readings at the sites avoids this coset. Otherwise a comparison on all labels would follow. Each full site has integral range at least one, since it spans the height plane.

Let the mass on $x$ tend to zero, starting with any strictly positive representation $\lambda$ of $w$ on $F$. The limiting open interval still misses the coset, since any point strictly inside it remains inside for small positive mass. It follows that every full site has range exactly one, and the weighted sum of minima is in the coset. This sum is constant as $\lambda$ varies by connectedness. Perturbing $\lambda$ by small multiples of arbitrary real affine relations on $F$ shows that the minima are an affine function of the projection. This function can be taken rational and extends to $x$. Subtract it. Now the full sites have readings zero and one with two labels at each value, and the signed coset over $w$ equals $\mathbb Z$. In particular $r(x)$ is an integer, by the displayed signed expression for $w$. For small positive mass $\epsilon$ at $x$ the possible readings fill
$$
\big(\epsilon r(x),\ 1-\epsilon+\epsilon r(x)\big).
$$
Avoidance of integers forces $r(x)\in\{0,1\}$.

Use the same $p-1$ choices from $F$ as in (1), with the single choice at $x$. In each full slot keep only the pair on the level $r(x)$. The projection and this reading both sum to zero modulo $p$. In a complementary height coordinate each slot offers a nonzero difference, so the $p-1$ independent choices cover the field by the one-dimensional sum argument. Thus the mixed zero sum lifts at large good split primes, a contradiction.

For the descent consequence consider the union of all displayed restrictions. Every active support there is contained in a deficiency-zero restriction, including those at a single site. Rationally based row spaces remain rationally based upon restriction. Thus the [rank argument](README.md#convert-the-local-conditions-to-dimensions-of-images) has only zero target spaces and gives a rational lift on this union. Sites outside it have no mixed comparison and can simply use subsets of a rational square. $\square$

### Extra information for parallelograms

Suppose all the four-point sets in $F$ are parallelograms. Use rational height coordinates on the restriction just obtained. Let $o_v$ be their centers and $y_x$ the height at $x$. For any rational strictly positive representation $\lambda$ of $w$ on $F$, the $p-1$ slots in (1) must miss $-y_x$. Reflection of the sum and the planar sum theorem force
$$
-y_x=\sum_{v\in F} ((p-1)\lambda_v+d_v)o_v\pmod p .
$$
Thus $y_x=\sum_v(\lambda_v-d_v)o_v$ over $\mathbb Q$. Varying $\lambda$ as above shows that $o_v$ is an affine function of $v$, and $y_x$ is its value at $x$.

Subtract this affine function so the parallelograms are centered and $y_x=0$. Write $G$ for the rank-two lattice generated by all within-site differences and choose one anchor $a_v$ at each full site. Then $2a_v\in G$ by central symmetry. For **every** displayed representation by the $d_v$, one must have
$$
\sum_{v\in F}d_v(2a_v)\ne0 \quad\text{in }G/2G .
$$
Indeed otherwise take one anchor at each site with odd $d_v$. Their sum is in $G$, hence can be canceled by a fixed list of within-site differences. Each such difference uses two slots from its own site by central symmetry, in either sign. At large split primes with $p-1$ divisible by twice the denominator of $\lambda$, the slot counts $(p-1)\lambda_v+d_v$ have exactly the required parities and grow without bound. Fill all unused slots with opposite pairs. This realizes zero, a contradiction.
