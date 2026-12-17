# Excluding two triangle components and one isolated edge

This proposed written argument excludes the last graph in [the tensor reduction](tensor-next.md) under full normal span, removable tag groups and no collinear triple of distinct tags. It is conditional on the preceding geometric and interpolation arguments and has not been formalized.

Use the 123-vertex setting of [the incidence note](incidence-next.md), with $M=13$ or $14$ carriers. The graph has two triangles and one separate edge. Each triangle group has two faces except for a single group of size one when $M=13$. The two faces at the separate edge each have one or two private sites. Every other face has one. We use the additional conclusion of the tensor argument that **if both faces at the separate edge have two private sites, no site lies on exactly those two faces**.

More generally, the proof only requires the total incidence bounds below, one or two private sites per carrier, at most two carriers with two private sites, and no exact pair site between such carriers. In particular it also covers thirteen carriers consisting of two full triangles and one further carrier with at most two private sites, provided each triangle has the normal-space property below and every triangle carrier has one private site.

## A hexagon of normals

For a triangle with three doubled groups, the six normalized exposing forms are vertices of a convex hexagon. Indeed their restrictions to $K^\perp$ have span of dimension two, since they are supported on the rank-two component. Their span before restriction has dimension at most three since $\dim K=1$. Normalization at one point puts them in an affine plane, where each is exposed by its own interior marker.

An original vertex thus belongs to all six carriers or to at most two, and a pair in the latter case is adjacent in the hexagon. Its evaluation cuts out a face of the hexagon whenever it has any zeros. Write $t$ for the number common to all six. The nine-vertex cap on any two faces gives at most $6(9-t)$ further vertices on two. The sum of sizes of the six faces is at most
$$
 6t+(123-t)+6(9-t)=177-t.
$$
For $D_{\rm tot}$ the total of all face sizes this gives
$$
 D_{\rm tot}\le
 \begin{cases}
 177+7\cdot32=401 & M=13,\\
 2\cdot177+2\cdot32=418 & M=14 .
 \end{cases}
$$

## Parity slots and the budget

Use the definitions from [the general counting argument](eleven.md) and [the unique-site refinement](thirteen.md). A private site has exactly one carrier. A pair site has exactly two. Both terms exclude original vertices. We have at most two pair sites on any given pair of carriers, at most one if either carrier has two private sites, and none if both do, by the additional conclusion above. Call a carrier with two private sites a double carrier.

For each carrier reserve a private color empty at vertices, combining two private singleton colors into one slot when no such empty color exists, as in the general counting argument. This leaves $32-M$ slots. The two private colors of each double carrier account for one of these slots, called special. Its pair-site count includes both colors, even when one of them was reserved as empty at vertices. Every ordinary slot represents one nonprivate color. All unused ordinary colors are retained.

Write $n$ for the number of vertices in a slot, $D$ for the sum of their carrier counts, $w=D+8-4n$, and $e$ for the number of pair sites in its color or colors. Let $u$ count those of the $e$ whose carrier pair has only one pair site globally. On an ordinary slot let $H$ count unordered vertex pairs with a midpoint on exactly two carriers, irrespective of the midpoint's color. Count a double at a vertex on a double carrier when two partners have private midpoints with that vertex on that carrier. Write $b$ for the number of doubles in the slot. On a special slot put $H=b=0$.

The matching bound of the unique-site refinement gives $\sum H\le\sum(3e+u)$. Indeed each pair site alone accounts for at most four pairs. For two sites with the same two carriers, the two matchings together are paths of at most four vertices, by alternate reflections, hence at most six edges in total on the at most nine common vertices.

We prove on ordinary slots
$$
 n+2e+\tfrac23u\le1+w+\tfrac23 H+b+\epsilon+\tfrac13 . \tag{1}
$$
The exception $\epsilon$ is one if, after discarding vertices of degree at least five and vertices counted by a double, the remaining vertices are two copies of each four-subset of a fixed set of five carriers, with no further vertices remaining. Otherwise it is zero. Only four slots can have this exception. Each carrier pair of the five contains six vertices in the pattern, so the five-sets overlap pairwise in at most one letter by the nine-vertex cap. Five such sets on at most fourteen letters would have at least eleven repeated incidences, but every repeat costs at least one of the ten pairs of sets.

For a special slot let $s$ count the vertices matching either private color, and $B$ count all doubles on this carrier over the ordinary slots. The two private sites have distinct colors, each matching at most one other lattice point including pair sites. Thus $n=s$, $e\le2-s$, $w\ge8-3s$. By [the private path count](eleven.md), $B\le16,10,0$ for $s=0,1,2$ respectively. To recall the argument, alternating paths on at most 32 vertices have at most four vertices per path, each contributing its number of internal vertices to $B$. A path with at least three vertices lies in the plane through its first vertex and the two private sites. Matching vertices lie on the line of the two sites and have no partners in the graph, so such a path has at most $4-s$ vertices by the plane cap. Consequently
$$
 P=1+w-n-2e-\tfrac23u\ge
 \begin{cases}
 11/3&s=0,\\
 7/3&s=1,\\
 1&s=2,
 \end{cases}
 \qquad B-P\le37/3 .
$$

Let $a\le2$ be the number of double carriers. Summing (1) and the special-slot identities, using $\sum b=\sum B$ and cancelling the pair-site charges, gives
$$
 123\le(32-M)+\sum w +4+\frac{32-M-a}{3}+\frac{37a}{3}.
$$
Here $\sum w=D_{\rm tot}+8(32-M)-492$ is at most $61$ for $M=13$ and $70$ for $M=14$. At $a=2$ the right side is at most $343/3$ or $122$ respectively. This is impossible, so it remains to prove (1).

## Ordinary slots with pair sites

The carrier sets of any two distinct lattice points of the color intersect, since their midpoint is a nonvertex lattice point. Its carrier set is exactly the intersection. At fixed first point, distinct second points yield distinct midpoints. As in the general counting argument, the pair sites of this color have distinct carrier pairs, and they form one edge, two incident edges or a triangle. A star of three distinct edges would already yield three different private midpoints at its center.

**One pair site on $AB$.** A vertex matching the color either contains just $A$ of those letters, just $B$, or both. If $u=0$ the carriers $A,B$ have one private site each. At most one vertex of each type occurs, by taking midpoints with the pair site. For $n=2$ both vertices have degree at least two, since a vertex with only one letter has already used its private midpoint with the site. For $n=3$ the vertex on both letters must share another letter with each of the first two types. Thus $D\ge7$ and at equality $H\ge2$. These suffice for (1), as do $D\ge0$ at $n\le1$.

If $u=1$, no vertex contains both letters since its midpoint with the pair site would be a second such site. There are at most two vertices on either side, and at most one on at least one of the sides since $A,B$ cannot both be double carriers. At $n=2$ both degrees are at least two. For opposite sides this follows from meeting each other. On the same side the two vertices must share a further letter, else they and the pair site would have three distinct private midpoints.

At $n=3$ write $x,y$ for the two vertices meeting the site only on $A$ and $z$ for the other one. Then $A$ is a double carrier, $x,y$ share a further letter, and every degree is at least two. In fact $D\ge8$. Otherwise one of $x,y$, say $x$, has degree two with letters $AC$. Both $y,z$ contain $C$, and the midpoint of $x,y$ is a pair site on $AC$. Hence $C$ cannot be a double carrier. Yet $x,z$ and $y,z$ have private midpoints on $C$, since $y,z$ have total degree at most five and each has a letter absent from the other. This contradiction proves the bound.

At $D\ge9$ we have $w\ge5$ and (1) follows directly. At $D=8$ we have $w=4$ and $H+b\ge1$. Indeed either $x,y$ give a pair contact or they have identical triples and $z$ has degree two. In the latter case $z$ meets both on the same single letter since it contains $B$, giving a double. This proves (1) here as well.

**Two pair sites on $AB,AC$.** Their midpoint is private on $A$. Any matching vertex on $A$ contains both $B,C$. Indeed, with just one private site on $A$ this follows by taking the two midpoints with the sites. When $A$ is a double carrier, it cannot share either pair with a matching vertex by the one-site bound on such pairs. Missing both $B,C$ would give a triangle of private midpoints on $A$, impossible. A vertex containing $ABC$ is unique and requires $u=0$. A matching vertex outside $A$ contains $BC$.

At $u=0$ there is at most one vertex outside $A$, since $B,C$ have one private site each. Thus $n\le2$, with $D\ge5$ at two. At $u>0$ all vertices contain $BC$ and there are at most two. At two, both $B,C$ are double carriers, by the midpoints with the pair sites. Hence no pair site on $BC$ exists. Both vertices must have degree at least three, giving $w\ge6$. These bounds imply (1) also at $u=2$.

**Triangle.** Every matching vertex contains at least two of its three letters and hence all three, by the argument for two sites. Thus $n\le1$, and $n=1$ implies $u=0$, $D\ge3$. This proves (1).

## Ordinary slots without pair sites and with a low degree

Here $e=0$. A vertex with no carrier can have no partner, and a vertex of degree one has at most two partners. Thus $n\le2$ gives $w\ge2$. At $n=3$ at most one degree-one vertex is possible since two would give a triangle of private midpoints. If it occurs $w\ge1,b\ge1$, otherwise $w\ge2$.

Now let $n\ge4$. A degree-two vertex on $AB$ has at most four partners. With zero, one or two double carriers among $A,B$ its private and pair capacities are respectively $(2,2),(3,1),(4,0)$. Repeated degree-two patterns are impossible. For two copies of $AB$, any further vertex containing both letters gives a triangle of pair midpoints on $AB$. Any further vertex meeting them on $A$ alone forces $A$ to be a double carrier, and there is at most one such vertex, since two against two give at least three distinct cross-midpoints. The same holds on $B$. Thus both letters would have to be double carriers, contradicting the original pair midpoint on $AB$.

At most three vertices have degree two, and at three they form a triangle $AB,AC,BC$. Every further vertex contains all three letters. It must meet all three pairs, and if it contains only $AB$ of the three letters, both $A,B$ are double carriers by its private contacts and those of the original $AB$ vertex with $AC,BC$. This contradicts its pair contact with $AB$.

At $n=4$ use $w\ge1,H\ge3$ for the triangle. With two degree-two vertices we have $w\ge2$ and each requires a pair contact or a double. Their pair contacts are distinct, so $H+b\ge2$. Otherwise $w\ge3$.

At $n=5$ let $j\ge1$ be the number of degree-two vertices. We have $w\ge3-j$ and $H+b\ge2j$ since each accounts for at least two contacts beyond its first private contact per letter. The pair contacts at these vertices are distinct. For $j\ge2$, this gives
$$
 1+w+\tfrac23H+b+\tfrac13\ge4-j+\tfrac43j+\tfrac13\ge5 .
$$
At $j=1$ the same bound suffices if $b\ge1$, or if $w\ge3$. In the remaining case $w=2,b=0$, all other vertices have degree three. The two partners containing $AB$ must meet the partner on $A$ but not $B$ beyond $A$, since it has already used its private contact with $AB$ on $A$ and there are no doubles. These are additional pair contacts, giving $H\ge4$. This proves (1) whenever a degree at most two occurs.

## Only degrees at least three

Delete all vertices of degree at least five. This decreases $w$ by at least one per deletion and cannot increase $H$. Write $m$ for the number of triples, meaning vertices of degree three, and reuse $n,H,w$ for the restriction. Keep $b,\epsilon$ from the original slot, so in particular $b$ bounds all doubles still present. Then $w=8-m$. It suffices to show
$$
 3(n+m-9)\le 2H+3b+3\epsilon .
$$
This holds for $n\le4$.

If $m=0$, further delete every remaining vertex originally counted by a double. At most $b$ such vertices are deleted. No doubles remain. The degree-four proof of [the unique-site refinement](thirteen.md) now gives $3(n'-9)\le2H'+3\epsilon$ on the remaining $n'$ vertices with $H'$ pair contacts. Indeed that proof uses only the single-letter cap at each vertex, the pair and triple caps, and the geometry of normalized normals. This suffices since $n\le n'+b$ and $H'\le H$.

Suppose $m>0,n\ge5$. A triple occurring at least three times excludes every vertex meeting it on a proper subset, and at most four vertices can contain it. With a doubled triple, a further vertex with any fixed proper intersection pattern is unique. Otherwise two against two give at least three distinct midpoints, where the capacity is at most two. Such a pattern consists of one double carrier or two single-private carriers. There are at most three possibilities in the triple. Thus $m\le5$. At least $n-4$ vertices meet the doubled triple on a proper subset. Each contributes two pair contacts or one double, so $2H+3b\ge3(n-4)$, sufficient.

Assume the triples are distinct. At a triple vertex $x$ let $s,t,g$ count its single-letter, three-letter and two-letter partners, and let $v$ count its doubles within the restricted slot. Then
$$
 s+t+g=n-1,\quad v\le2,\quad s\le3+v,\quad t\le3,\quad g\le6-2v .
$$
For the last bound, one double carrier reduces two pair capacities by at least one each. Two double carriers exclude their mutual pair altogether and reduce the other two capacities by at least one each. In particular $n\le13$.

We also have $g+st\le H+b-v$. Each of the $s$ partners has already made a private contact with $x$. With each of the $t$ containing partners it shares just that letter or also the one extra letter of the containing partner. The former costs a double at the single-letter partner, and can happen only once there. The latter costs a pair contact disjoint from the $g$ at $x$.

We obtain two inequalities
$$
 H+b\ge n-2+(s-1)(t-1)+v,\qquad
 2H+b\ge\sum_x(g+v)\ge n(m-4).
$$
The first rewrites $H+b\ge g+st+v$. For the second, sum $g+v\ge n-4-t$ over the $m$ triple vertices and use $\sum_x t\le4(n-m)$, since each degree-four vertex can contain at most four distinct triples.

When $s=0$ or $t=0$ we have $g+v\ge n-4$, so in all cases $H+b\ge n-4$. For $m\le2$ this suffices since $2(n-4)\ge3(n+m-9)$ for $n\le13$. For $m\ge7$, or $m=6$ and $n\le9$, use
$$
 n(m-4)-3(n+m-9)=(m-7)(n-3)+6\ge0 .
$$

It remains to treat $3\le m\le6$, with $m\le5$ when $n\le9$. Suppose $2H+3b<3(n+m-9)$.

* For $n\ge9$, we have $H+b<n+2$ since $n+3m\le31$. Thus $s+t-v\le5$. Otherwise $s-v=t=3$ and the first inequality gives $H+b\ge n+2$. Hence every $g+v\ge n-6$, so $2H+b\ge m(n-6)$. This contradicts the supposition since $m(n-6)-3(n+m-9)=(m-3)(n-9)\ge0$.
* For $n=8$, we have $H+b<n$ since $n+3m\le27$. Thus $s+t-v\le4$. Otherwise $s-v,t$ are both at least two and one is at least three, giving $H+b\ge n$. Hence $2H+b\ge m(n-5)=3m>3(n+m-9)$.
* For $5\le n\le7$, we have $H+b<n-2$ since $n+3m\le23$. At each triple vertex either $s=0$ or $t=0$. Thus $2H+b\ge m(n-4)$, whose excess over $3(n+m-9)$ is $(m-3)(n-7)+6\ge2$.

This proves (1) and excludes the remaining graph.
