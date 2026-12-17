# At least thirteen carriers at 123 vertices

This written argument assumes the inputs and notation of the [incidence argument](incidence-next.md). It extends the [unique-site estimate](twelve.md). It has not been formalized.

**Claim.** A 123-vertex candidate has at least **thirteen carriers**, allowing multiple private sites and shared sites of arbitrary multiplicity.

A private site is any nonvertex lattice point with exactly one carrier. A *pair site* has exactly two. In particular these counts include boundary sites. Write $p_A$ for the number of private sites on $A$, truncated at three. Recall that at most one carrier has $p_A=3$. Its private sites are either exactly three noncollinear points or a collinear set. Call this carrier exceptional when it exists. For distinct carriers $A,B$ write $AB$ for the carrier set $\{A,B\}$, and similarly for triples. We use the bound
$$
 e_{AB}\le 3-\max(p_A,p_B)
$$
on the number of pair sites with carrier set $AB$. Recall that at most nine vertices lie on any pair of carriers and at most four on any triple. The carrier set of a midpoint is the intersection of the two carrier sets. At a fixed point distinct partners give distinct midpoints. Even if the exceptional carrier has more than three collinear private sites, at most two partners of any vertex give private midpoints on it, since those partners would be collinear.

## Counting private midpoints twice at a vertex

On a nonexceptional carrier within a parity class of vertices, call $(x,A)$ a double if the vertex $x$ has two distinct partners giving private midpoints on $A$. This requires $p_A=2$. For each such carrier draw a graph on its vertices, joining pairs with midpoint one of the two private sites $q,r$. These pairs automatically have matching parities. Each vertex has degree at most two, and the degree-two vertices count the doubles on $A$.

The graph consists of paths, each on at most four vertices. Indeed the edges on a path alternate midpoints, so every second vertex advances by the same nonzero vector $2(q-r)$ up to the choice of sign. This excludes cycles and a fifth vertex would give three collinear vertices. A path with at least three vertices lies in the plane spanned by its first vertex and $q,r$.

The private colors are the parities of the private sites. A private site's parity occurs only at lattice points on its carrier, since a midpoint with a point outside would have no carrier. Thus private colors of distinct carriers are disjoint. A unique private site has its color to itself. When there are two private sites $q,r$, their colors differ, since otherwise bisecting them gives a third private site. Each has at most one other lattice point of its color. These possible points are $2r-q$ and $2q-r$, respectively.

Suppose $s=0,1,2$ of the private colors at a two-site carrier occur at vertices. Each such vertex is the only vertex of its color and lies on the line through $q,r$, so is disjoint from every nontrivial path in the graph. A path on at least three vertices therefore has at most $4-s$ vertices by the plane cap. Since a carrier has at most 32 vertices, the numbers of doubles for $s=0,1,2$ are at most **16, 10, 0**, respectively.

## Private contacts on the exceptional carrier

If an exceptional carrier $J$ exists, there are no pair sites involving $J$. For each vertex count its private contacts on $J$ after the first, so vertices with zero or one contribute zero. Let $c$ denote the sum of these extras in a slot. We claim there are at most 32 in total.

For collinear private sites the corresponding private-edge graph has maximum degree two, so this follows immediately. If one vertex has a private color of $J$, it must be on that line by taking a midpoint with a private site of its color. If there are two such vertices, no extras are possible. A vertex with two private partners gives a triangle in the plane through that vertex and the line. Its three vertices are off the line, since a vertex on the line can have at most one other vertex on that line and all its private partners must be there. This would give five coplanar vertices.

For three noncollinear private sites, the private-edge graph has no four-cycle. Its four successive midpoints would satisfy an alternating sum relation, impossible by affine independence and distinct consecutive midpoints. Each connected component has at most as many edges as vertices. Indeed, let $P$ be the plane through the three sites. Components in $P$ have at most four vertices and the assertion follows by absence of four-cycles. Outside $P$, successive reflections alternate between two distinct planes parallel to $P$, so each component is bipartite with at most four vertices in each part and maximum degree three.

For parts of sizes $a\le b'\le4$ no pair of vertices in the smaller part has two common neighbors. Thus the degrees on the larger side satisfy $\sum\binom{d_i}{2}\le\binom a2$. For $a\le3$ this gives $\sum d_i\le b'+\binom a2\le b'+a$. For $a=b'=4$, more than eight edges would force nine edges and degrees $3,2,2,2$ on each side. The degree-three vertices cannot be adjacent. Their two remaining neighbors on each side could have no edges between them, and two of those neighbors would then share a second neighbor. Hence the degree-three vertices are joined by three length-three paths with different first edges. Along each path between them, with successive midpoints $q_i,q_j,q_k$, the endpoint sum is $2(q_i-q_j+q_k)$. By affine independence the middle midpoint $q_j$ is determined, since it differs from both adjacent ones. Yet one of the three first edges must itself use this midpoint, impossible. This proves the edge bound. In a nontrivial component with $v$ vertices and $l$ edges the extra count is $2l-v\le v$. This gives the claimed 32.

## Slot inequality and summation

Make one reservation per carrier. For a one-site carrier remove its empty private color. For a carrier with multiple private sites remove one empty private color if possible. Otherwise combine two singleton private colors into one slot, as justified below. This leaves $32-M$ slots. For a slot write $n$ for its number of vertices, $D$ for their total number of carrier incidences, and $w=D+8-4n$.

For an ordinary slot, meaning a color that is not private, let

* $e$ be the number of pair sites of that color,
* $H$ be the number of unordered vertex pairs in the slot whose midpoint is a pair site of any color,
* $b$ be the number of doubles on nonexceptional carriers,
* $c$ count the extras on the exceptional carrier, zero in its absence,
* $t=1$ if $n=3$ and all three vertices have degree one, and $t=0$ otherwise.

If $t=1$, the three vertices have the same carrier and their midpoints form a triangle of private sites. This is possible only on the noncollinear exceptional carrier and in at most one slot since the midpoints determine the original vertices.

We prove the inequality
$$
 100n+256e\le 250+137w+64H+51b+33c+88t. \tag{1}
$$

For each two-site carrier, put the pair sites of **both** its private colors into the count $e$ of its one remaining slot. This slot has $n=s$, $w\ge 8-3s$, $e\le2-s$, and no vertex pairs of the same color. Its surplus $250+137w-100n-256e$ is at least $834,579,324$ respectively for $s=0,1,2$. This pays 51 per double on this carrier, by the bounds $16,10,0$ above. There are no doubles on a one-site carrier.

There is no pair site of a private color of the exceptional carrier because any such site would belong to this carrier. For collinear private sites there are exactly two colors, since lattice points on a line have at most two parities and two closest private sites cannot be bisected. There are at most two matching vertices altogether. The one remaining slot after reservation has surplus at least $1346,835,324$ for zero, one, two matching vertices respectively. This covers $33c$ summed over all slots, since two matching vertices exclude any extras. In the one-vertex case, components of the private graph with at least three vertices lie in a plane through that matching vertex and the line of private sites. The matching vertex has no private partner on this carrier and is separate from these components. They have at most three vertices by the plane cap and no triangles since the midpoints are collinear. Thus at most ten extras are possible in this case.

For three noncollinear private sites the three colors are distinct and each has at most two matching vertices, by taking midpoints with the corresponding private site. All matching vertices lie in the plane of the three sites, hence at most four match in total. If no color is empty, two are singleton colors as required for the reservation. A color with two matching vertices has $D\ge6$. Their midpoint cannot be private on this carrier, since together with the original private site the vertices make the two reflected points $2q_j-q_i,2q_k-q_i$ with midpoint $q_j+q_k-q_i$, distinct from all three private sites. Nor can it be a pair site. Thus the surpluses for remaining empty, singleton, two-vertex and paired singleton slots are respectively at least $1346,835,872,324$. There are two such slots, at most one being a paired singleton slot. The combined surplus is at least $1159$, covering $33\cdot32+88=1144$.

Consequently, after summing, the private-color surpluses cancel all $51b+33c+88t$ terms. Every pair site serves as midpoint of at most four disjoint vertex pairs by the nine-vertex cap on two carriers, so $\sum H\le4\sum e$ and the pair terms cancel as well. As $\sum D\le32M$,
$$
 100\cdot123\le250(32-M)+137\big(32M+8(32-M)-4\cdot123\big).
$$
The right side is increasing in $M$ and equals $12124$ at $M=12$. This proves the claim once (1) is shown.

## Ordinary slots containing pair sites

Any two distinct lattice points of one color have a nonvertex lattice midpoint and thus intersecting carrier sets. The pair sites of one color have distinct carrier pairs since two equal pairs would give a third site on the same pair. Three different pairs cannot have a common letter since their three private midpoints there would be distinct. Thus the pairs form one edge, two incident edges, or a triangle.

**One site $r$ on $AB$.** A matching vertex is on $A$ or $B$. At most $p_A$ are on $A$ alone among these two, by their midpoints with $r$, and likewise for $B$. At most one is on both, possible only if $p_A=p_B=1$ since its midpoint with $r$ is a second pair site on $AB$. Hence $n\le4$. At $n\le2$, $w\ge2$ suffices and holds since matching vertices have degree at least one. At $n=3$ a vertex with degree one would have three private midpoints with its two partners and $r$, impossible. Thus $w\ge2$ here too. At equality all degrees are two. There cannot be a vertex on both $A,B$, since then $p_A=p_B=1$ and its midpoint with an $A$-only vertex would coincide with that vertex's midpoint with $r$. Thus there are two on one side, say $A$. Their mutual midpoint is nonprivate there because they already give both private sites with $r$. Hence $H\ge1$, giving (1).

At $n=4$ there are two vertices on $A$ alone and two on $B$ alone. The two on either side must share a further carrier since both its private sites have already been used with $r$. If one vertex has degree two, say $AC$, both $B$-side vertices must contain $C$, as must its $A$-side companion. This gives a pair contact on $AC$, so $C$ cannot be exceptional. The companion cannot also have degree two since the four cross-midpoints would then include at least three distinct private sites on $C$. Here and below two sets of two points have at least three distinct sums, by ordering on a generic linear functional. Thus each side has total degree at least five. At $D=10$ each side has a degree-two vertex, so $H\ge2$ by their same-side contacts. Also $b\ge1$ since the $AC$ vertex has both opposite vertices as private partners on $C$. This gives (1) at $w=2$, while $w\ge3$ suffices by itself.

**Two sites $r,s$ on $AB,AC$.** A matching vertex on $A$ must contain both $B,C$ if $p_A=1$, since otherwise a midpoint with one site equals $(r+s)/2$. When $p_A=2$ it can contain neither $B$ nor $C$ by the pair bound. But then taking its two midpoints with $r,s$ along with $(r+s)/2$ gives three private sites, impossible. Thus at most one matching vertex is on $A$, and its presence requires $p_A=p_B=p_C=1$. A matching vertex outside $A$ must contain $BC$ and there are at most $p_B$ such vertices by their midpoints with $r$. Hence $n\le2$ and $w\ge4$, sufficient for (1).

**Triangle.** If there are three sites on $AB,AC,BC$, a matching vertex contains at least two of these letters. Applying the preceding argument at any contained letter shows it contains all three and is unique. This gives (1).

## Small ordinary slots without pair sites

Here $e=0$. At $n\le2$ we have $w\ge0$, which suffices. At $n=3$ the inequality follows from $w\ge1$ unless two vertices have degree one. In that case all three midpoints are private on the same exceptional carrier, so $c\ge3$. This gives (1) at $w=0$, and $t=1$ supplies the additional 88 needed at $w=-1$.

A degree-one vertex at $n\ge4$ forces $n=4$ and three private partners on the noncollinear exceptional carrier. Each partner has degree at least three. Otherwise it too has three private partners there since no pair contact can involve the exceptional carrier. Two such vertices would give a private four-cycle, impossible. Hence $D\ge10$ and $w\ge2$, sufficient. We may now assume all degrees are at least two.

Three copies of a degree-two pattern $AB$ would give three pair sites on it. Two distinct patterns cannot both be doubled since the four cross-midpoints would give at least three private sites on a carrier which also has a pair site. Three distinct degree-two patterns form either a triangle or a star. In a star of three the common carrier is exceptional, so none of the pairs repeats and any fourth vertex through the center would give four vertices with all pair midpoints private there. This is impossible: already the first three private midpoints form a triangle, excluding the collinear case, and in the noncollinear case no private four-cycle exists.

At $n=4$ a slot with $w=0$ therefore has degree-two patterns $AB,AB,AC,BC$. Thus $H\ge1$ and $b\ge2$ by pairing the $AC,BC$ vertices with the two $AB$ vertices. At $w=1$ there are three degree-two vertices. If a pair repeats or they form a triangle, $H\ge1$, since the remaining vertex meets a triangle in at least two letters. In a star $c\ge3$. These estimates give (1), and $w\ge2$ suffices by itself.

At $n\ge5$ there cannot be a doubled $AB$ together with $AC$. Both $A,B$ are nonexceptional. A further vertex containing $AB$ gives three sites on this pair. A further vertex containing $A$ but not $B$ gives at least three private cross-midpoints on $A$ between the doubled pair and that vertex together with the $AC$ vertex. Two further vertices must therefore contain $B$ without $A$, giving at least three private cross-midpoints on $B$, again impossible. Thus at most three vertices have degree two.

At $n=5$ we have $w\ge0$. Each degree-two vertex accounts for at least two pair contacts, doubles or exceptional extras in total by counting its four partners. At $w=0$ there are three degree-two vertices. In a triangle none of the three letters can be exceptional. Indeed a further vertex must contain at least two triangle letters, and no triangle pair with an exceptional letter can have a pair site. For a triangle $JA,JB,AB$ both further vertices would have to contain $AB$ without $J$. The $JA$ vertex would see them and the original $AB$ vertex via three distinct private midpoints on the nonexceptional carrier $A$, impossible. Thus all three letters are ordinary. The three degree-two vertices do not make pair contacts with each other, so $H+b\ge6$. In a star the two remaining vertices must contain all three leaves and omit the center. Thus $b\ge3$ at the leaves and $c\ge3$ at the center. Either bound gives (1).

At $n=5,w=1$ choose two degree-two vertices. If neither contains the exceptional carrier then $H+b\ge3$, since at most one pair contact is counted twice. If exactly one contains it, they do not have the same pattern and $H+b+c\ge4$ with $H+b\ge2$. If both contain it, their carrier sets are $JA,JB$ with $J$ exceptional and $A\ne B$. Any further vertex on $J$ must miss $A,B$ by the pair bound. At most one such vertex exists: two would give a private triangle and a private four-cycle on $J$. Thus each of the two chosen vertices has at most two private partners on $J$, and at least two on its other carrier. Again $H+b+c\ge4$ with $H+b\ge2$. All these bounds give (1), and $w\ge2$ suffices by itself.

## Six vertices with a degree-two vertex

A degree-two vertex on $AB$ has at most $p_A+p_B+e_{AB}\le5$ partners. At $n=6$ with $A,B$ nonexceptional, equality forces $p_A=p_B=2$, with two partners meeting it on $A$ alone, two on $B$ alone, and one on $AB$. A repeated $AB$ is impossible since it would give at least three private cross-midpoints with its two $A$-only partners.

Suppose instead that a degree-two vertex has pattern $JB$ with $J$ exceptional. Then it must have three private partners on $J$ and two on $B$. Its three partners on $J$ all have degree at least three by absence of a private four-cycle on the noncollinear carrier $J$. Its partners on $B$ cannot have degree two either, since a $BC$ partner would require three private sites on $C$ by meeting the three partners on $J$, which all miss $B$. Thus $w\ge1$. At $w=1$ the other five vertices are triples. The three partners on $J$ must have identical triples. Otherwise at least two of their three mutual contacts are private on $J$, again giving a private four-cycle with the degree-two vertex. But a partner on $B$ meets these three identical triples in the same one or two nonexceptional letters, requiring three distinct sites of that pattern, impossible. Thus $w\ge2$, which with $b\ge1,c\ge2$ gives (1).

It remains to consider degree-two vertices on nonexceptional carriers. If exactly one occurs, $w\ge1$, $b\ge2$, $H\ge1$. At $w=1$ all other vertices are triples. The two $A$-only partners have a nonprivate mutual midpoint, since the two private sites were used with the degree-two vertex. Unless they have identical triples, they give another pair contact. The same holds for the $B$-only partners. If both sides have identical triples within each side, the four cross-midpoints have the same carrier set of size one or two. This requires the exceptional carrier by the three-sums bound, giving $c\ge4$. So at $w=1$ either $H\ge2$ or $H\ge1,c\ge4$. This proves (1).

For two degree-two vertices $x=AB,y=AC$, each needs a second private partner on $A$, say $p$ for $x$ and $q$ for $y$. They cannot coincide since that gives a private triangle on $A$. The same argument forces $p$ to contain $C$ and $q$ to contain $B$, so $yp,xq$ are pair contacts. Moreover $x+p=y+q$ since both midpoints are the other private site on $A$. The midpoint of $p,q$ is distinct from both these private sites: equality with $(x+y)/2$ would imply $p=y,q=x$ using the displayed sum identity. Thus $p,q$ share another letter. If $p,q$ are triples then their intersection has exactly two letters, since they differ in $B,C$.

With exactly two degree-two vertices, $w\ge0$, $b\ge4$, $H\ge2$. At $w=0$ all other vertices are triples and the preceding paragraph gives $H\ge3$. With three degree-two vertices the patterns form a triangle $AB,AC,BC$ since all their letters are nonexceptional. The three partners required to contain $AB,AC,BC$ respectively are distinct by the same argument applied around the triangle. Thus $w\ge-1$, $b\ge6$, $H\ge3$. At $w=-1$ all other vertices are triples and the preceding paragraph gives $H\ge6$ by counting contacts among those three as well. These bounds give (1).

## Large slots with degree at least three

Let $n\ge6$ and assume all degrees are at least three. Write $m$ for the number of degree-three vertices and $z$ for the number with degree at least five, so $w\ge8-m+z$.

If $m>0$, fix a triple $ABC$ of a degree-three vertex. At most three partners contain its whole triple, and the other partners are bounded by
$$
 p_A+p_B+p_C+e_{AB}+e_{AC}+e_{BC}\le9
$$
using $e_{AB}\le3-(p_A+p_B)/2$ and its permutations. Thus $n\le13$. Counting at each degree-three vertex, at most three partners meet it on one letter apart from the extra partners counted by $b,c$, so
$$
 2H+b+c\ge m(n-7).
$$

For distinct degree-three triples, each meets every other in one or two letters, so $2H+b+c\ge m(m-4)$. Consider repetitions. A triple appearing at least three times can coexist with at most one other triple vertex. Any different triple must meet it on the exceptional carrier, and two further vertices would give four or more cross-midpoints including a noncollinear triangle. Thus $m\le4$ in this case.

Two copies of $ABC$ allow at most one further triple for each proper intersection pattern except the exceptional singleton, by the three-sums bound. A nonexceptional pattern must be either a single letter with two private sites or a pair of letters each having one private site. Thus if $ABC$ excludes the exceptional carrier, at most three further triples are possible. If $A$ is exceptional, at most two others meet the doubled triple on $A$ alone, by the same bound with three against two. At most two more intersect it on $B,C$ or $BC$ in total. Therefore $m\le6$ with repetitions. At $m=5$ we always have $64H+51b+33c\ge51$. This follows from the distinct-triple bound or from the three further vertices each contributing a pair contact or a double or exceptional extra with a doubled triple.

For $1\le m\le n\le13$, $n\ge6$, set aside temporarily $m=6$ with repetition. Use $64H+51b+33c\ge32(2H+b+c)$. The resulting lower bound for the surplus in (1) is
$$
 250+137(8-m)-100n+32\max(0,m(n-7),a_m),
 \qquad a_m=\begin{cases}m(m-4)&m\ge6,\\0&m<6.\end{cases}
$$
It is nonnegative except at $(m,n)=(5,7)$ where the stronger bound just given suffices. For $m\le3$ the minimum is at $n=13$. For $m=4,5$ it is at $n=7$. For $m\ge6$ it is at $n=\min(13,m+3)$, giving at least eight units of surplus.

In the remaining case $m=6$ with a doubled $ABC$, the linear bound $2H+b+c\ge6(n-7)$ suffices at $n\ge9$. At lower $n$ the patterns are forced by the repetition count. There are two further triples meeting $ABC$ on the exceptional letter $A$, one on $B$ and one on $C$. In particular $b\ge2$. Only the two further triples through $A$ could repeat, so there are at most two doubled patterns altogether. Counting nonidentical contacts among the six triples gives $2H+b+c\ge6\cdot2-4=8$. For $n\le8$ this gives $64H+51b+33c\ge32\cdot8+19\cdot2=294$, enough since $w\ge2$.

## Slots with all degrees at least four

Here $w\ge8+z$. We claim $H+b\ge n-z-10$. Keep only degree-four vertices, delete an endpoint of every pair contact, and delete every vertex counted by a double. Among the remaining vertices no pair meets in exactly two carriers, and at a fixed vertex each nonexceptional letter gives at most one single-letter contact.

If any remain, fix one with letters $ABCD$. Classify its partners meeting it in three letters by the omitted letter. Let $g$ be the number of distinct omissions present. For $g\le1$, all vertices meeting the fixed one in at least three letters, together with itself, lie on one common triple and number at most four. There are at most six single-letter partners, giving at most ten vertices.

For $g\ge2$, every partner meeting it in three letters has the same fourth letter $E$ outside $ABCD$, since different omissions with different extra letters would meet in exactly two letters. Every two of the $g+1$ groups, one for each omission and one for $ABCD$ itself, share a triple and so have combined size at most four. Summing over pairs of groups gives at most $2(g+1)$ vertices. A single-letter partner cannot meet the fixed vertex only on an omitted letter. It would have to contain $E$ to meet the partner omitting that letter, and then would meet a partner with a different omission in exactly two letters. Each single-letter partner therefore meets the fixed vertex in a letter present throughout the $g+1$ groups. It cannot contain $E$ since this would give a pair contact with any group using $E$. Thus it meets every member of all $g+1$ groups in that same one letter. For $g\ge3$ this is impossible since a fixed vertex has at most three private partners per carrier. For $g=2$ there are at most four singleton contacts, one per common nonexceptional letter and at most three on the exceptional one. In every case the total is at most ten, proving the claim.

For $n\le17$ we may therefore use
$$
 250+137w+64H+51b-100n\ge1346+137z+51\max(0,n-z-10)-100n\ge0.
$$
For $n\ge18$ count at each degree-four vertex. At most twelve partners share three or more of its letters by the triple cap. At most four meet it on one letter apart from the extra partners counted by $b,c$. Thus $2H+b+c\ge(n-z)(n-17)$. The surplus is at least
$$
 1346+37z+\big(32(n-17)-100\big)(n-z).
$$
This is positive for $n\ge21$, and also for $18\le n\le20$ by substituting $z=0$ in its minimum. This finishes (1) and the proof.
