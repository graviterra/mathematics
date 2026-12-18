# A private center and the exclusion of spatial model 2

[Setup and notation](spatial.md) · [Heavy lines and terminality](spatial2.md) · [Specialization](triangle.md#rational-specialization-and-supports)

**Theorem.** In dimension six an admissible array with $N>L(6)$ and full rational projection of dimension three cannot project into model 2. This proof uses the written middle-nine lemma, the finite checks specified below and the lower-dimensional inputs of the spatial note. It has no Lean verification.

The useful choice is to protect the **relations among the exterior labels** of a comparison. This can allow the reading on its private center to change. In one of the cases below the primary reading would extend globally if it belonged to a particular plane of readings. Its exclusion from that plane supplies the missing rational exterior relations.

## Sites and supports

In model 2 use the following names for sites, also denoting their populations by the same letters. Site numbers are zero-based in the [coordinate arrays](spatial.md#coordinates-and-covers).

$$
\begin{array}{c|rrrrrrrrrrrrrr}
 &A&B&C&D&E&F&a&b&c&d&e&f&g&h\\\hline
 i&1&4&2&9&5&7&0&3&13&12&8&10&6&11\\
 x&0&0&0&2&1&1&0&0&4&4&2&2&1&3\\
 y&0&1&0&1&0&1&-1&0&2&1&0&1&0&1\\
 z&0&2&1&1&0&2&0&2&2&0&0&2&1&1
\end{array}
$$

Write $H$ for the last eight sites, the facet $x-2y+z=2$. Use coordinates $(x,z)$ on it. The four other facets have the following centers and opposite pairs.

| Center | Pairs | Facet equation |
|---|---|---|
| $C$ | $Ba,Ab$ | $x=0$ |
| $D$ | $Ac,Bd$ | $x-4y+2z=0$ |
| $E$ | $Ae$, also $e=(a+d)/2$ | $z=0$ |
| $F$ | $Bf$, also $f=(b+c)/2$ | $z=2$ |

The equations give the five bounding inequalities, pointing toward the other sites. Checking integer points in $0\le x\le4,-1\le y\le2,0\le z\le2$ gives exactly the displayed sites. A signed integral mean of the projection must be one of these. A positive representation is confined to every supporting facet at the mean.

The selected sets are $H$ and up to four further sets $J_C,J_D,J_E,J_F$. At $C,D$ take the center and every pair with both ends present. At $E$ take the center and $A$, including $e$ if present and $a,d$ if both are present. This requires $e$ or both $a,d$. Use the analogous convention at $F$. Omit a set with no exterior representation. All sets take all labels at the indicated occupied sites. Below, $A,\ldots,F$ are always occupied.

These choices cover every mixed-site comparison. At $C,D$ the two members of each pair have equal weight. At $E$ a representation using other sites must use $A$ and, after removing center mass, give it half the weight. The opposite half represents $e$. The same applies at $F$. Each selected $J$ is active by positive averaging and the signed center label. In each, a signed mean at the center must use that center, by parity of the total weight on the other sites. Sites belonging to no selected set can be filled separately from a rational unit nine. At each of $C,D,E,F$ the center labels are private to their set.

## The count

We give the integer loops explicitly to make the finite parts reproducible. Each site has capacity nine. Put $O=A+B+C+D+E+F$. Since $|H|\le Y=L(5)$ and $N\ge\max(97,2Y+1)$, one has $O\ge49$. Use these twelve collinear triples, in the order shown and with the middle site between the others.
$$
\begin{array}{rrrrrr}
 BCa & ACb & ADc & BDd & AEe & BFf\\
 agf & bge & ehc & fhd & aed & bfc
\end{array}
$$
Write $L_i$ for their loads starting with $L_1$. Each costs at most $X=L(4)\le\lfloor(N-1)/4\rfloor$, or at most 19 with a nine at its middle by the [middle-nine test](tetrahedron.md#two-tests-on-lines).

1. Loop over $A,\ldots,F$ in $4,\ldots,9$ of sum $O\ge49$. Loop over $N=97,\ldots,2O-1$. Put $T=\lfloor(N-1)/4\rfloor$.
2. Loop over $a,\ldots,h$ in $0,\ldots,9$ of sum $N-O$. Apply exactly the twelve triple tests above, each load at most $T$ and also at most 19 with a middle nine. For speed bound $a,\ldots,f$ first by the first six tests and at each step require the unused capacity to cover the remaining sum.
3. The counts are as follows. In every table $|H|\ge45$.

| $N$ | 97 | 98 | 99 | 100 | 101 | 102 | 103 | Higher |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Tables | 824984 | 97917 | 53382 | 14697 | 7576 | 34 | 8 | 0 |

In particular $X\le25$. Mark possible nonterminal sets using the following rules, even if a set was omitted.

* Mark $C$ if $C\le8$, $\max(L_1,L_2)\le18$, and neither $(A=9,b\ge5)$ nor $(B=9,a\ge5)$ holds. Use the corresponding rule for $D$ with $L_3,L_4$ and its indicated pairs.
* Mark $E$ if $E\le8$, $L_5\le18$ and it is false that $A=9$ and either $e\ge5$ or $\min(a,d)\ge5$. Use the corresponding rule for $F$.

Here is why these tests are necessary. On a nonterminal $J$ activity forces deficiency exactly two. There is just one extra rational reading $s$ modulo the projected coordinates, with nonzero height covector. Normalize its image on integral projected relations to $\mathbb Z$, and subtract one center value. Readings attainable at the center using every label positively form an open interval missing $\mathbb Z$. Its closure contains all readings at the center and all averages giving that center. Arrange the interval in $[0,1]$ by integral translation. The center has at most four labels per level. At any exterior site the reading differences are integral. A population of five forces range at least one by the planar cap, and nine forces at least two. The weighted sum of ranges in any representation is at most one. These facts give the width exclusions. A complete diagonal of mass at least 19 makes the restriction terminal by the [straddling-line test](spatial2.md#terminal-restrictions-and-binary-levels), or by the line bound itself if it is the whole set. At $E$ a diagonal of mass at least 19 includes $e$, and $a,d$ straddle it if both are used.

On each table mark sites of size at least five as large. Join large sites on each of the twelve triples with load at least 21. Test the connected components for meeting every selected set and containing $A,B$ if $C$ or $D$ is marked, $A$ if $E$ is marked, and $B$ if $F$ is marked. **Every table has such a component.** The test can be run by starting with singleton large sites and merging all classes meeting the large sites of each qualifying triple. Any component meeting all selected sets here has an edge, since their common intersection is empty.

Use this component to fix one rational frame for the three heights $u$ by [transport on heavy lines](spatial.md#rationality-from-lines). Within-site differences there are rational. On every selected set $J$ the rational space
$$
 G_J=\{v\in(K^3)^*: vu+\phi(p)\text{ is rational-valued on }J
                    \text{ for some affine }\phi\}
$$
is contained in $\mathbb Q^3$ in this frame, by evaluation on three independent differences. Its dimension is three minus the deficiency. We can therefore specialize all selected sets simultaneously, retaining all rational rows on subsets of terminal sets. For a nonterminal set we can even fix its primary reading on projected relations, by rational linear equations. We still have to handle the comparisons that survive this reading.


## The facet with two interior points

For possible nonterminal $H$ keep a table only if the following tests pass.

* For $L_7,L_8,L_9,L_{10}$ require load at most 18 if occupied sites straddle the line. The four triggers are $b\max(c,d,e)>0$, $a\max(c,d,f)>0$, $d\max(a,b,f)>0$, $c\max(a,b,e)>0$.
* For $ab\max(c,d,h)>0$ require $g\le8$. For $cd\max(a,b,g)>0$ require $h\le8$.

The first test is terminality by straddling. In the second the center is interior to the occupied polygon. For instance $g$ is interior to each triangle $abc,abd,abh$. If occupied it gives activity and the interval argument gives the bound.

The following successive cases exhaust the remaining tables, counting each just once.

| Condition | Count |
|---|---:|
| One of $abc,abd$ has all sites large with $g$ occupied, or one of $acd,bcd$ has all sites large with $h$ occupied | 57868 |
| All of $c,d,e,f$ large with $h$ occupied, or all of $a,b,e,f$ large with $g$ occupied | 8 |
| After possibly reflecting $z$ to $2-z$, $1\le a,d\le4$ and $b,c,f,g,h\ge5$ | 122 |

Each case has an occupied interior point and lifted dimension five. Thus if nonterminal the full rational projection on $H$ has dimension three.

**First two cases.** At the indicated interior point $q$ use the interval argument for the extra reading $s$. Every surrounding site in the indicated triangle or rectangle has positive integral width. In a positive representation on them all widths therefore equal one and the minima average to zero. Varying the weights shows that the minima are affine on the surrounding sites. Subtract this affine function. Every reading on $H$ lies in $[0,1]$, since a small positive weight on any label can be completed to $q$ by the surrounding sites using only their minima or only their maxima. The reading is integral on these sites and $q$, which generate the projected affine lattice. Indeed $b,c,d,h$ generate the parity lattice $x\equiv z\bmod 2$, as do $c,d,e,f,h$. The other cases follow by reflection. Subtracting an integral affine combination with the same projection shows integrality on every label. Thus there is a nonconstant binary reading.

**Any binary reading suffices.** The occupied interior point prevents such a reading coming from the base alone. Each level costs at most four per site and nine per line by the two residual heights. Loop over its eight populations in $0,\ldots,4$. On triples 7 through 12 require sum at most eight or one of $144,333,441$ in the listed order by [Kryeziu, Lemma 4.1](https://arxiv.org/pdf/2612.26343#page=15). The counts at 22, 23 and 24 are $194,56,10$ with none higher. Each level has at least $45-24=21$ labels in dimension at most four, hence is rational. Select both as well as $H$. They require no change of frame and cover all comparisons surviving the reading. This case implies $b+c+f\le18$.

**Last case.** Suppose no binary reading exists. A further projection into a doubled triangle is impossible by [the 44-label bound](triangle3.md#a-second-doubled-triangle-costs-at-most-44). That proof only needs a full rank-three rational projection in dimension five with two residual heights, $X\le25$ and the population lower bound. Thus we can use the twelve bounded models for this local projection.

Write $M$ for a bounded model in its own three coordinates. The old $z$ has $b,c,f$ at the top and $g,h$ in the middle. Each of these five sites requires at least two points of $M$ over it. Hence the top contains three noncollinear occupied points. The old $z$ is integral affine in the generated lattice and primitive. Use the following loops on each $M$.

1. Take every distinct primitive normal $u$ to a noncollinear triple, with both signs. For every attained value $k$ of $u\cdot v$ use levels $k,k-1,k-2$ as top, middle, bottom. Require at least $6,4,2$ sites on them.
2. Take each distinct primitive vector $m$ proportional to $u\times(v-w)$ for two distinct top sites, with first nonzero entry positive. This includes the required second coordinate up to affine changes by $u$ and scaling, by taking two sites over $b$. Use $m\cdot v$ as transverse coordinate. After exchanging left and right if needed, choose top values $B'<C'$ for $b,c$ and a middle value $G'$ for $g$. The remaining values are
$$
 F'=(B'+C')/2,\quad H'=G'+(C'-B')/2,\quad
 A'=2G'-F',\quad D'=2H'-F',\quad E'=(A'+D')/2.
$$
3. Count points on the prescribed level at each prescribed value. Require at least two over $b,c,f,g,h$, at least one over $a,d$, and total capacity at least 45, using the smaller of nine and four times each count.

The only outputs, listing counts in order $a,\ldots,h$, are
$$
\begin{array}{c|c|c}
 M&\text{counts}&\text{number}\\\hline
10&(1,2,2,1,2,3,2,2)&3\\
12&(1,2,2,1,1,3,2,2)&2 .
\end{array}
$$
In all five, index each of $b,c,f,g,h$ by the **third coordinate of the model** starting at zero. Each index occurs once per site up to its count minus one. Substitution gives equally spaced triples
$$
 (b_i,f_i,c_i)\ (i=0,1),\qquad (a,g_1,f_2),\qquad (d,h_1,f_2).
$$
Now use subscripts for their populations. Necessarily $b,c\le8$, leaving 72 of the 122 original tables. For each take $R=\min(4,13-a-g,13-d-h)$, an upper bound for $f_2$ by the last two triples since $g_1\ge g-4$, $h_1\ge h-4$. For $b_0=b-4,\ldots,4$ and $c_0=c-4,\ldots,4$ put $b_1=b-b_0,c_1=c-c_0$. Loop over $0\le f_0,f_1\le4$ and apply the same nine-label tests to the first two triples. **No table has $f\le f_0+f_1+R$.** Hence $H$ is terminal or covered by the binary construction.


## Changing the reading at a private center

For a nonterminal $J$ among the four small facets, keep its primary reading $s$ as normalized above. Write $\sigma$ for its height covector in $G_J$. At each occupied center level $t=0,1$ take the center labels there and all exterior labels usable with positive weight in an average at the center with reading $t$. Call the set $I_t$.

An endpoint is on a supporting plane of $(p,s)$ on which $s$ is affine in $p$. Indeed the center is relative interior in the base of $J$ and the endpoint is extremal over it, so a nonvertical supporting plane exists by linear programming duality. All labels of $I_t$ are on that plane. Averaging the representations gives activity if there are exterior labels. Thus $I_t$ is terminal since its restricted height rank beyond the base is at most two. Every comparison at the center has integral reading and uses a center label. Exterior-only comparisons at other means are covered separately. The two center levels have disjoint private labels. Without exterior contact use a hollow square or a subset in the residual plane at that level.

Here are two ways to deal with exterior contact.

* **Three labels with rational differences.** If an exterior site contributes three labels with rational differences in the common frame, their two independent differences span $\ker\sigma$. Independence follows from the dimension-one cap two. The coefficient space of $I_t$ contains $\sigma$. If proper it is a plane, and a second covector giving a rational reading has rational values on both differences. Subtract a multiple of $\sigma$ to make it rational by solving the two rational equations. Select $I_t$ in simultaneous specialization.
* **Rational exterior relations.** Suppose the height vector on every rational base relation of the exterior labels of $I_t$ has rational coordinates. Fix these vectors for a basis of relations in the specialization. Take two rational complementary height coordinates to $\sigma$. Subtract affine functions of the base from them on $I_t$ to make them zero at an exterior affine basis. The adjusted exterior heights are rational and fixed. The [fixed-data lemma](triangle.md#fixing-rational-data-on-part-of-a-support) fills the center rationally in these coordinates while retaining every needed row on subsets. Its strict gain follows from activity since $s$ is affine here. Undo the affine adjustment using the new rational exterior heights after specialization. Leave the primary coordinate at its required reading. Only private labels at this level change.

In both constructions it suffices to preserve $s$ modulo a base adjustment. Fixing its values on projected relations of $J$ allows the original $s$ to be read by adding that adjustment.

## The two pairs through C

The count is symmetric under the permutation $(C\,D)(a\,d)(b\,c)(g\,h)$ and under $(E\,F)(A\,B)(a\,b)(c\,d)(e\,f)$. There are 89 tables marked at $C$, 71 with $a,b$ both occupied and 18 with one absent. On these tables $c,d,e,f$ are large, $L_3,L_4,L_5,L_6\ge21$, and $H$ fails the tests for possible nonterminality. These are further checks on the same loops.

Suppose $J_C$ is nonterminal. The heavy lines $ADc$ and $BDd$ make all relations of $J_D$ rational in the common frame. Indeed they meet at $D$, which is large here, and their two midpoint relations span the relations among the five sites. The lines with centers $E,F$ are likewise in the frame.

We claim $\sigma\notin G_H$. Work modulo $\mathbb Q$ in $K$ and suppose otherwise. Then $\sigma u$ is affine on $H$ and on the facet of $D$. On the facet of $C$ it is affine on the selected set. If one diagonal is missing we may include its remaining large site $A$ or $B$ by affine extension, since the differences there are rational. The functions on the $C,D$ facets agree along $AB$ and extend to one affine function in space. They agree with the function on $H$ at $c,d$ and at least one of $a,b$, hence throughout $H$. The two remaining centers agree by the heavy lines through $E,F$. Lifting the coefficients from $K/\mathbb Q$ to $K$ gives an extra global rational reading, a contradiction.

Thus $G_H$ and $\sigma$ span the rational covectors. They give rational values on differences at each exterior site of $J_C$, using the known frame at $A,B$. They also do so on the relation $a+B-b-A$ when both pairs occur. For $\sigma$ this is by definition. For $G_H$ use $d-c=A-B$ on $J_D$ and $a-b=d-c$ on $H$. These projected equalities hold for evaluated heights modulo $\mathbb Q$. Hence the exterior relations are rational and the private-center construction applies. This deals also with $D$ by reflection.


## The median through E

There are 10405 tables marked at $E$. In all, $A,E\ge7$. Suppose $J_E$ is nonterminal. Since $A$ is large and contributes weight one half, its reading range is one or two. At each endpoint with exterior contact all participating $A$ labels are at the corresponding extremum and all labels at that extremum can participate. If the range is one, each extremum has at least three labels since the other costs four. The first private-center test applies using the frame at $A$.

For range two the opposite part of any representation has zero width. Thus if $a,d$ both occur they each cost at most four. The count at $E$ leaves the following cases.

* There are 64 marked tables with $1\le a,d\le4$, all with $\max(a,d)\ge3$. In these $L_2,L_3\ge21$ and $b,c$ occur.
* There are 18 with $\min(a,d)=0$, all with $e\le2$.

In the first case assume $a\ge3$ by reflection. All its labels have equal reading, and the whole site participates at each endpoint since the representation with weights $1/2,1/4,1/4$ on $A,a,d$ has width one. The line $ACb$ of load at least 21 is straddled by $B,a$ on the facet of $C$. Therefore this facet is rational by the [strengthened straddling test](spatial10.md#rationality-of-the-three-side-facets). Since $A$ is large and in the common frame, all differences at $a$ are rational. The first private-center test applies.

In the second case only the pair $A,e$ can contribute. Again use the first test whenever at least three labels of $A$ participate. Otherwise the two ends have at most two labels each. We give a direct replacement after specialization, keeping the ends. Work at this endpoint in the two residual rational heights. Require distinct labels at each end by nonzero minors during specialization, possible by original admissibility.

If both gaps are present and parallel, take a nonzero linear reading killing their direction, and adjust by an affine function on the base so it takes zero at one end and one at the other. Fill the center with a binary square in coordinates including this reading. Any mixed comparison would use both values, which is impossible. Otherwise take a reading giving gap one on every present gap, and align the minima at zero by a base adjustment. Use two center labels at each binary value, discarding extras if needed. A comparison must use a single value. If both ends occur at this value, they are singleton labels. For the last coordinate put the center pair at their average plus and minus one. After subtracting the affine interpolation of the ends, the signed center total is odd, so the signed last coordinate is an odd integer. A positive comparison using the ends lies strictly between $-1$ and $1$. With an end absent any two distinct center values work. This completes the replacement. The same argument applies at $F$.

All linear constraints and open conditions invoked above are simultaneously satisfied before specialization. After choosing rational heights, any secondary replacements affect only the indicated private center levels, keeping their primary readings. Every projected comparison is covered, so the result is a rational admissible tuple of size $N>L(6)$, impossible. $\square$
