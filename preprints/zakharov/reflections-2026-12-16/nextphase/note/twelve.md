# A parity inequality excludes twelve carriers with one private site each

**Proposed result.** In the [123-vertex setting](incidence-next.md), if every maximal marked face has exactly one private site, there must be at least **thirteen** such faces. This permits nonvertex sites shared by any number of faces. It uses the lower-dimensional caps and the two-site bound for each exact carrier pair. The geometric argument is written mathematics.

Here a private site is any nonvertex ambient lattice point lying on just one carrier, including its boundary. Call a nonvertex lattice site lying on exactly two carriers a pair site. A carrier's unique private site is its interior marker. Its parity cannot occur at any other lattice point in the hull. Taking the midpoint would give a different private site. Remove the $M$ private colors and keep all $32-M$ remaining slots, including empty ones.

In each remaining color define

* $n$ as the number of vertices and $D$ as the sum of their carrier counts,
* $w=D+8-4n$,
* $e$ as the number of pair sites **of this color**, and
* $H$ as the number of unordered pairs of vertices **of this color** whose midpoint is a pair site of any color.

The distinction between these last two counts is important. Midpoints can change color. Each pair site supports at most four disjoint vertex pairs because two carriers have at most nine common vertices. Thus $\sum H\le4\sum e$ only after summing over the colors.

**Slot inequality.** For every remaining slot,

$$
6n+20e\ \le\ 2+13w+5H.
$$

Indeed this is enough. We have $\sum D\le32M$, so summation and cancellation give

$$
58\cdot123 \le 3392+310M.
$$

At $M=12$ this would read $7134\le7112$.

## Slots containing pair sites

All carrier sets within a color intersect pairwise, using the midpoint. The midpoint has precisely the intersection of the two carrier sets. There are at most two pair sites with any prescribed pair of carriers by the [interpolation argument](incidence-next.md). Two such sites of identical carrier pair cannot have the same color since their midpoint would be a third. The pairs of carriers within one color therefore form a star or triangle. Three distinct edges of a star would give two different private midpoints with one fixed edge. Hence $e\le3$.

For $e=1$, write $r$ for the site on carriers $A,B$. A matching vertex on $A$ but not $B$ is forced to be $2q_A-r$, where $q_A$ is the sole private site on $A$. There is at most one such vertex, one on $B$ alone, and one on both, the last by the two-site bound applied to its midpoint with $r$. This gives $n\le3$. If two of these vertices are present, neither can have degree one. For instance the vertex on $A$ alone has already used its sole possible private midpoint on $A$ with $r$. So $D\ge4$ at $n=2$. At $n=3$ the vertex on both must meet the $A$-only vertex on a further carrier for the same reason, so $D\ge7$. In every case $6n+20e\le2+13w$.

For two pair sites $r,s$ on $AB,AC$ their midpoint is $q_A$. A matching vertex on $A$ must contain both $B$ and $C$, since the midpoint on just $A$ with $r$ would make it equal to $s$, and conversely. There is at most one such vertex by the pair-site bound on $AB$. A vertex missing $A$ must contain $BC$ and is also unique by its midpoint with $r$. Hence at $e=2$, $n\le2$ with $D\ge5$ for $n=2$. For a triangle of pair sites a matching vertex must contain all three letters, so $n\le1$, with $D\ge3$ when occupied. These give the inequality.

## Slots without pair sites

Here $e=0$. For $n\le3$ the inequality follows from $D\ge0$ at $n=0,1$, $D\ge2$ at $n=2$, and $D\ge6$ at $n=3$. A vertex of degree one has at most one partner of the same parity. A degree-two vertex has at most four partners, at most two with private midpoints and at most two with pair midpoints.

For $n=4,5$ at most three vertices have degree two. In fact their two-letter sets form an intersecting family. Three copies are impossible by the two-site bound, a repeated pair with a different pair gives two private midpoints by fixing the different pair, and three distinct pairs in a star give two private midpoints by fixing one pair. Thus three degree-two vertices form a triangle $AB,AC,BC$. Each remaining vertex contains all three letters. It must meet all three pairs, and if it contains only $AB$ among them, the $AC$ vertex has two private midpoints on $A$. When the triangle occurs, $D\ge3n-3$ and $H\ge3(n-3)$. Otherwise, with $b\le2$ degree-two vertices, $D\ge3n-b$. At $n=5,b=1$ the degree-two vertex sees at most two private midpoints and thus $H\ge2$. At $n=5,b=2$ each of these two vertices has at least two pair midpoints, counting at most one pair twice. Thus $H\ge3$ in this last case, and the inequality follows in all cases.

## Large slots

Take $n\ge6$. Let $m$ count degree-three vertices and $z$ vertices of degree at least five. Then $w\ge8-m+z$. We record the estimates in detail to make this argument independent of the previous ten-carrier count.

A triple of carriers has at most four common vertices by independence of three exposing forms and the plane cap. For repeated degree-three patterns, a triple appearing at least three times has no different triple in the slot. A different triple would give at least three private midpoints on one carrier or at least three pair sites on one pair. A doubled triple permits at most three other triples. They must meet it in two letters, and each pair of letters admits at most one such partner. Two partners would produce at least three distinct cross-midpoints by the elementary two-set sum bound. Thus $m\le5$ with repetition, and at $m=5$ repetition gives at least six pairs counted by $H$.

Suppose instead that the degree-three triples are distinct. For each carrier consider the simple graph obtained by removing its letter from the triples containing it. Its maximum degree is two. Otherwise three triples give three distinct pair sites. Any edge meets at most two others and misses at most one, since each disjoint edge gives a private midpoint with the fixed edge. A fixed triple therefore meets at most six others. Indeed at each of its three letters, count a meeting in that letter alone with weight one and a meeting also at a second letter with weight one half. The contribution at each letter is at most two. If there were seven triples, all letters used would occur exactly four times, impossible since $4$ does not divide $21$.

Thus $m\le6$. For five distinct triples at least three pairs meet in two letters, and for six at least six do. This follows by subtracting at most $\lfloor3m/2\rfloor$ single-letter meetings from $\binom m2$. In particular

$$
 m=5\implies H\ge3,\qquad m=6\implies H\ge6.
$$

A fixed degree-three vertex can have at most three partners meeting it in one letter and three containing its whole triple. Thus $2H\ge m(n-7)$, and if $m>0$ then $n\le13$ by adding at most six pair-site partners.

For $m>0$ these estimates imply $6n\le2+13w+5H$. For $m\le2$ use $n\le13$. For $m=3,4$, use $2H\ge m(n-7)$ when $n\ge8$. For $m=5,6$ use the stated fixed lower bounds through $n=9$ and the linear bound thereafter.

Finally let $m=0$. Through $n=17$ the result follows from $w\ge8$. A degree-four vertex has at most four single-letter partners and at most twelve partners sharing three or more letters. Each of its four triples is in at most four vertices counting itself. The remaining partners cost pair sites. Thus $2H\ge(n-z)(n-17)$. For $n\ge18$ we have $2H\ge n-z$, and any degree-four vertex forces $n\le29$ by adding the twelve possible pair-site partners. If all vertices have degree at least five, $w\ge8+n$ suffices. Otherwise $n\le29$ and

$$
2(2+13w+5H)-12n\ge212-7n+21z>0 .
$$

This proves the slot inequality and the result.
