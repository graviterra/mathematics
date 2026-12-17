# At least eleven maximal marked faces at 123 vertices

This is a proposed written deduction from [four-face localization](rank-five/four-carriers.md), the [interpolation duality](rank-five/duality.md), and the bounds and interpolation inputs of [the 124 argument](rank-five/obstruction-rank4.md). It retains the hypotheses of those arguments. It does not exclude 123 vertices.

Let $X$ be a unit configuration with $123$ vertices in its generated lattice $\mathbb Z^5$. A carrier is a maximal marked face as in the four-face note. Write $U_F=X\cap F$, $M$ for the number of carriers, $I(x)$ for the carriers containing $x$, and $d(x)=|I(x)|$. Sites counted as private or shared below are **nonvertex** ambient lattice sites in the hull. Each has at least one carrier. Each carrier has a private relative-interior site. A positive average has carrier set the intersection of the participating carrier sets.

The quartic evaluations on $X$ are independent. Write $e_j(x)=\bar x^{\otimes j}$, with $\bar x=(1,x)$, and $S=\operatorname{Sym}^4\mathbb Q^6/\langle e_4(X)\rangle$, of dimension three.

## When four extra sites fail interpolation

**Boundary supplement.** Suppose the rank-four unit configuration $U$ has a nonzero cubic relation $h$. Every rational point of $\operatorname{conv}U$ outside $U$ is cubically separable from $U$. The interior case is the duality lemma linked above. If a boundary point $q$ had a representation $e_3(q)=\sum\beta_u e_3(u)$, choose a facet through $q$ with defining affine equation $L=0$. Then $\beta L\in P_2^\perp=hP_1$, so $\beta L=h\ell$ for some affine $\ell$. Full support of $h$ makes $\ell$ vanish on the vertices spanning this facet. Thus $\ell=cL$ and $\beta-ch$ represents $q$ on the facet alone. This contradicts cubic separation in dimension at most three.

**Four sites.** Take four distinct rational nonvertices $Q$ in $\operatorname{conv}U$, for a unit configuration $U$ of affine dimension at most four. The quartic rows on $U\cup Q$ are independent unless the four sites lie on a line through two vertices. In that exceptional case the six collinear points indeed give a dependence.

To prove this let $A=\operatorname{aff} Q$ and $a=\dim A$. In any quartic relation multiply the coefficients by an affine form vanishing on $A$. This gives a cubic relation on $U$. If that cubic relation space is zero, the original relation is supported on $A$. If the space is nonzero and $a\le2$, the same conclusion holds. Indeed $U$ then has dimension four. A nonzero such product would require every original vertex coefficient to be nonzero by full support. Multiplication by these coefficients would inject the space of affine forms vanishing on $A$, of dimension $4-a\ge2$, into a space of dimension one. For the remaining case of a cubic dependence and $a=3$, separate each $q\in Q$ by a cubic using the boundary supplement, and multiply by an affine selector on the four affinely independent sites. This excludes every added coefficient and finishes that case.

For a relation supported on $A$ with $a=3$, apply the same selector argument to $U\cap A$ using cubic separation there. With $a=2$ use quadratic separation from $U\cap A$ and a quadratic selector on $Q$. For the latter, two of the three nontargets lie on a line missing the target, and one further linear factor kills the third. Empty vertex sets need only the constant separator. With $a=1$, any five points interpolate in degree four, giving exactly the stated exception.

## Private sites and exact carrier pairs

Any three or fewer private sites of one face have independent classes in $S$, by single-face localization and the cited interpolation lemma. Four private sites of one face have dependent classes. Localization and the preceding result put them on a chord between two original vertices. If there are more, every further one lies on that same chord by keeping three of the initial four. All nonvertex sites on an original chord have the same carrier set.

Let $p_F$ be the number of private sites, truncated at three. Fix a vertex $x$. Among distinct same-parity partners $y\ne x$ at most $p_F$ yield a private midpoint on $F$. Indeed, when the sites are collinear the corresponding $y$ lie on a line, giving at most two by the line cap. Use the literal number of sites for the other cases.

For distinct carriers $F,G$ let $e_{FG}$ count sites with carrier set **exactly** $\{F,G\}$. Then
$$
 e_{FG}\le 3-\max(p_F,p_G).
$$
Otherwise one can choose four sites in $F$, each private to $F$ or shared by exactly this pair, including at least one of each kind, interchanging the faces if necessary. Localize a quartic dependence of their classes to $F,G$. Multiplication by an affine form exposing $F$ gives a cubic relation on $U_G$ missing the nonempty set of vertices in $F\cap G$. Full support in dimension four and cubic independence below that dimension force all coefficients outside $F$ to vanish. The four-site result on $F$ now gives a contradiction, since the carrier set cannot change along an open chord.

## At most one exceptional face

Use the simultaneous section $T$ of $S$ proved in the four-face note. Expose $F$ by a form $f_F$ taking value one at a fixed interior point of the hull. These forms are vertices of their convex hull, exposed by their respective interior markers. Any three distinct forms are linearly independent by normalization and extremality.

Choose a private interior marker $q_F$, put $s_F=[e_4(q_F)]$ and let $K_F$ be the space of forms killing $T(s_F)$ by contraction. The restriction in the 124 proof applies verbatim since it concerns a single lifted tensor. In detail, if $K_F$ contains another exposing form $f_G$, contraction of
$$
 T(s_F)= e_4(q_F)+\sum_{x\in U_F}c_xe_4(x)
$$
expresses $q_F$ cubically on the indicated vertices because $f_G(\bar q_F)\ne0$. Those vertices with nonzero coefficients must span affine dimension four by cubic separation in lower dimension. The boundary supplement implies cubic independence of $U_F$. The resulting map from $K_F$ into the cubic relations on $U_F\cup\{q_F\}$ has image of dimension at most one and kernel of dimension at most one, since the homogenized support spans dimension five. Thus $\dim K_F\le2$ whenever it contains a foreign exposing form.

There are at least three carriers because two cover at most 64 vertices, leaving a same-parity pair outside with midpoint on neither face. If $p_F=3$, the form $f_F$ kills the entire image of $T$ by independence of three private classes. Two such faces would contradict the restriction for a third face. Call the possible single such face exceptional.

The same reasoning gives the following tag restrictions, with a tag meaning the line $\mathbb Q s_F$.

* A tag occurs on at most two faces. If there is an exceptional face, all tags are distinct except possibly between it and one other face.
* The private classes of a two-site face span a plane in $S$ killed by its exposing form after lifting. Each tag can belong to the planes of at most one foreign two-site face. With an exceptional face, no tag of a nonexceptional face can lie in a different two-site face's plane.

## Parity slots

Every face reserves one color empty at vertices or two distinct singleton colors whose vertices belong to it. The reservations on different faces are disjoint. In fact, the parity of an interior marker cannot occur at any lattice site outside its face, by taking a midpoint. For each relative-interior lattice site $q$ draw one arrow to $(q+x)/2$ for each vertex $x$ of its parity. Each target is another relative-interior lattice site.

If there is no empty marker color then each marker has an outgoing arrow. With only one marker this is impossible. If the markers are collinear, all matching vertices lie on their line, at most two vertices. There must be at least two marker colors, since two distinct markers of minimum distance could otherwise be bisected. Thus there are two singleton colors. If the markers are noncollinear, there are exactly three by the chord result. Their parities are distinct, since otherwise there would be a fourth marker at a midpoint. Every matching vertex is in their plane, so at most four vertices match the three colors altogether. At least two colors are singletons as claimed.

Of the 32 colors, discard the reserved empties and combine each reserved pair of singletons into one slot. This leaves $32-M$ slots, with unused colors allowed. Each paired slot contains two vertices of degree at least one.

## The degree estimate

For an ordinary parity class of size $n$ write $D=\sum_x d(x)$ in this class. The following estimate also applies to a paired slot.
$$
  3n-D\le \frac49(13-n) .
$$
Allow an extra two on the right for at most one class. We give the details.

In an ordinary repeated class every two carrier sets intersect, by taking the midpoint. At a fixed vertex all midpoints with distinct partners are distinct.

* A degree-one vertex on $F$ limits $n$ to four. When $n=3$ and two vertices have degree one, the three midpoints are distinct private sites on $F$ forming a triangle. This is possible on only the exceptional face, and that triple of midpoints determines the three vertices by reflection. Thus it costs the one permitted extra two. At $n=4$ the face would be exceptional. Two degree-one vertices would produce at least three private cross-midpoints with the other two, plus their own midpoint, impossible since the first degree-one vertex already forces three distinct sites and a collinear family would limit $n$ to three. Here the sumset bound $|A+B|\ge |A|+|B|-1$ follows by ordering along a generic real linear functional. If the other three vertices all have degree two, each contains $F$ in its carrier set. No two of the three patterns can coincide by the exact-pair bound at $F$. All pair midpoints would then be private on $F$, again impossible. In all other degree-one cases $3n-D\le4$.
* In the absence of degree one, the degree-two patterns form an intersecting family of pairs, a star or a triangle. Three copies of one pair would give three distinct midpoints on that exact pair, impossible. Two distinct pairs cannot both be doubled. Their cross-midpoints would force an exceptional common carrier by the sumset bound, whereas a doubled pair requires a site on the exact pair. Four distinct patterns in a star are impossible since all six midpoints would be private on the common carrier, with at least four distinct sites including a noncollinear triangle. A star of three distinct patterns with one doubled is likewise impossible by counting the cross-midpoints of the doubled pair with the other two vertices. Thus at most four vertices have degree two.
* Four degree-two vertices can only be a triangle of patterns with one pair doubled. Write the doubled pair as $AB$ and the others as $AC,BC$. Any further vertex must contain at least two of $A,B,C$. Containing $AB$ produces three midpoints with exact pair $AB$, counting the original double. Containing $AC$ without $B$ produces at least three private cross-midpoints on $A$ with the doubled pair and the original $AC$ vertex. But $A$ cannot be exceptional. The case $BC$ is symmetric. Thus for $n=5,6$ at most three vertices have degree two.
* A degree-two vertex with pair $FG$ has at most $p_F+p_G+e_{FG}\le 3+\min(p_F,p_G)\le5$ partners. Hence $n\ge7$ forces every degree to be at least three.
* For $n\ge7$ there are at most thirteen degree-three vertices. Fix one triple $ABC$ if one occurs. The three independent exposing forms cut out an affine subspace of dimension at most two, so the triple occurs at most four times. Other degree-three patterns meet the fixed triple in one or two carriers. Their number counted with multiplicity is bounded by the distinct midpoints with the fixed vertex, hence by
$$
 \sum_{i\in\{A,B,C\}}p_i+
 \sum_{\{i,j\}\subset\{A,B,C\}}e_{ij}
 \le \sum_i p_i+\sum_{i<j}\left(3-\frac{p_i+p_j}{2}\right)=9.
$$
Therefore $3n-D\le\min(0,13-n)$ in this range.

These bounds imply the displayed estimate. At $n\le4$ the ordinary budget is at least four, at $n=5,6$ it is at least three, and a singleton costs at most three. The paired slots cost at most four.

Summing now yields
$$
 369-32M\le369-\sum_F|U_F|\le\frac49\big(13(32-M)-123\big)+2.
$$
At $M=9$ the left side is 81 and the right side is $722/9<81$. Decreasing $M$ only increases the difference. Thus **$M\ge10$**.

In particular there are at least five distinct tags. If there is an exceptional face there are at least $M-1$ distinct tags.

## Refinement excluding ten carriers

The following strengthens the conclusion to **$M\ge11$**. Assume $M=10$. There are 22 slots. In each put
$$
 w=D+8-4n.
$$
Since $D$ sums to at most $320$, we have $\sum w\le320+176-492=4$.

### Coarse bounds on the slot weights

At $n\le5$ the previous estimates give $w\ge0$ except possibly for one three-vertex class on the exceptional face, with $w\ge-1$ there. A negative weight requires all three vertices to have degree one, hence three noncollinear private sites on their common face.

At $n=6$ we claim there are at most two degree-two vertices, giving $w\ge0$. Otherwise examine three degree-two vertices.

* A doubled pair $AB$ with a further $AC$ forces two private sites on $A$. No other vertex can contain $A$. Containing $AB$ violates the exact-pair bound by three midpoints, and containing $A$ without $B$ gives at least three private cross-midpoints on $A$, impossible at a doubled pair. Thus the other three vertices contain $B$ without $A$, forcing three private sites on $B$, again impossible.
* Three distinct pairs in a star give a private triangle on their common face $A$. Any further vertex containing $A$ would see all three via private midpoints, since no exact pair can involve $A$. Four vertices with all pair midpoints private are impossible. The three remaining vertices must therefore contain all three leaves of the star. Each leaf would have at least three private sites, impossible.
* For the triangle $AB,AC,BC$, every further vertex contains at least two of $A,B,C$. If all three further vertices contain all three carriers, the original $AB$ vertex sees three exact-pair sites. Otherwise suppose a further vertex has $AB$ without $C$. Now both $A,B$ have two private sites by pairing the two $AB$ vertices with the $AC,BC$ vertices respectively. There is already an exact $AB$ midpoint, so no additional vertex can contain $AB$. An additional vertex with $AC$ but not $B$ would produce at least three private cross-midpoints on $A$ with the two $AB$ vertices and the original $AC$ vertex. The other case is symmetric.

For $n\ge7$ all degrees are at least three. Let $m$ be the number of degree-three vertices. We show $m\le8$, hence $w\ge0$.

Suppose a triple has multiplicity $r\ge2$, necessarily $r\le4$. For each proper nonempty intersection pattern with the triple, every vertex of the triple group and every other degree-three vertex giving this pattern pair across the two groups. With capacity $c$ for that pattern the sumset bound permits at most $\max(0,c-r+1)$ such other vertices. Here the capacities are the actual private counts and exact-pair counts, except that on an exceptional carrier with collinear private sites we use a separate argument. If the cross-midpoints must be on a line then either group has size at most two by fixing one vertex of the opposite group. Thus the exceptional singleton pattern contributes at most two others, also for three noncollinear private sites. No exact pair involving it contributes. For $r=2$ without an exceptional carrier in the triple, each two-private carrier contributes at most one other vertex, and each pair of one-private carriers at most one, totaling at most three others. With an exceptional carrier there are at most two others on it, plus at most two in total from the two ordinary carriers and their pair. For $r\ge3$ all ordinary singleton and pair patterns are excluded and only the exceptional singleton could contribute. This proves the required bound in the repeated case.

For distinct triples form the simple graph at carrier $i$ whose edges are the pairs obtained by deleting $i$ from the triples containing it. Its maximum degree is two. Three edges at $j$ would give three different midpoints on the exact pair $ij$. An edge thus meets at most two other edges. Each edge disjoint from it gives a private midpoint on $i$. If $i$ is exceptional no two edges can meet, and at most three edges occur by the private triangle argument. Otherwise there are at most five edges. Five would force a five-cycle since every edge has to meet two others. Disjoint pairs of edges would themselves give a five-cycle, impossible to split into two matchings as required by the two private sites. Thus each ordinary graph has at most four edges.

Fix one degree-three vertex. At each of its three carriers count other degree-three vertices meeting it only there with weight one and those meeting it there and at one other carrier with weight one half. This totals $m-1$. At an ordinary carrier the contribution is at most $2+1/2$, since it sees at most three other edges including at most two disjoint ones. At an exceptional carrier it is at most two. Hence $m\le8$.

### What the private colors force

The parity reservations may use **all private sites**, even those on the boundary of their carrier. In fact a private site's midpoint with any distinct site of the same parity has the same single carrier, by the intersection property. Therefore its color cannot occur outside its carrier. Colors of private sites on distinct faces are disjoint. The earlier arrow argument applies unchanged. Make these reservations before computing the slot weights. Empty slots have weight eight, ordinary singleton slots weight at least five, and a repeated class of size two or a reserved pair of singletons has weight at least two.

* Two private sites have distinct colors. Each has at most one matching vertex, since two would give a third private site. Two empty colors leave an unreserved empty slot. One empty and one singleton leave a singleton slot of weight at least five.
* On an exceptional carrier with three noncollinear private sites their colors are distinct and each has at most two matching vertices. As before the plane cap gives at most four matching vertices altogether. Whether reserving an empty color or a pair of singletons, at least four units of weight occur on the slots of these colors. They are disjoint from any negative slot. For collinear private sites there are at least two colors and at most two matching vertices altogether, giving at least two units of weight.

Since $\sum w\le4$, a two-private carrier must use two singleton colors. Indeed even the one-empty one-singleton possibility would require a negative slot, and then the exceptional carrier alone costs four additional units. Write its two sites as $q,r$. The matching vertices are $2r-q$ and $2q-r$. In an ordinary repeated class no vertex $x$ can use both private sites as midpoints. Otherwise $x$, its two partners $2q-x,2r-x$, and the two distinct singleton vertices give five different vertices in the plane spanned by $x,q,r$. This contradicts the plane cap.

Thus **at a fixed vertex in a repeated class an ordinary carrier supplies at most one private midpoint**. A degree-two vertex now has at most four partners, either one private midpoint on each carrier and at most two shared, or at most three private on an exceptional carrier and one on the other with none shared. In particular $n\ge6$ implies all degrees are at least three.

### At most six triples and the two large slots

For $n\ge6$ we improve the bound to $m\le6$. With a repeated triple, the earlier estimates already give this. For distinct triples the weighted graph count is now at most two per carrier, using at most one disjoint edge at an ordinary carrier. This gives $m\le7$. Equality requires every ordinary carrier used to occur four times, and the exceptional carrier, if used, three times. Neither $21$ nor $21-3$ is divisible by four. This rules out seven.

Consequently every slot of size at least six has weight at least $8-m\ge2$. There are at most two such slots because only one slot can have weight $-1$. Each large slot contains a degree-three vertex, since otherwise it would cost at least eight. Thus it has size at most thirteen. Indeed fixing that vertex, all partners containing its entire triple lie with it on a common plane, giving at most four vertices including the fixed one. The remaining partners cost at most nine by the singleton and pair calculation above, which applies also to partners of higher degree.

One large slot would give at most $13+21\cdot5=118$ vertices. Thus there are exactly two. No face has multiple private sites, since their reserved colors alone would cost at least two more units even allowing the negative slot. Each large slot therefore has weight exactly two. It consists of **six distinct degree-three patterns and only degree-four vertices besides**. For distinctness, two copies of a triple permit at most three others by the repeated-triple estimate with all private counts one. Three or four copies permit no others.

### A class with six triples has size at most eleven

Assume a large slot has $n\ge12$. Use letters for carriers and identify its degree-three vertices by their patterns. Each degree-three vertex has five other degree-three partners. In the weighted count above, a carrier contributes at most $3/2$ unless its graph has four edges. Thus some carrier $A$ has four edges. Since at most one other edge can be disjoint from any fixed edge, each meets two others and the graph is a four-cycle. Name the four vertices
$$
 x=ABC,\qquad u=ABD,\qquad v=ACE,\qquad z=ADE.
$$

Every degree-three vertex has at least two degree-four partners containing its whole triple, since at most nine partners can meet that triple properly. For $x$, such partners must also meet $z$ beyond $A$, since $xz$ already uses the sole private midpoint on $A$. Their only possibilities are $ABCD$ and $ABCE$. At most one of each occurs. Indeed, $ABCD$ meets $v$ in $AC$, and $xv$ already uses one exact $AC$ midpoint. Two copies of $ABCD$ would supply two more via $v$. Likewise use $u$ for $ABCE$. Hence $n=12$ and both patterns occur. Applying the same reasoning around the cycle gives the four degree-four vertices
$$
 ABCD,\quad ABCE,\quad ABDE,\quad ACDE.
$$
No other vertex contains $A$. For instance $x$ already sees the full capacity of intersections $A,AB,AC,ABC$ through the other seven displayed vertices, with two whole-triple partners as just proved.

Each cycle vertex meets the remaining four vertices once in each of the two singleton patterns outside $A$ and twice in the pair outside $A$. These capacities $1,1,2$ are forced since all four partners miss $A$. Each remaining vertex meets every edge of the four-cycle on $B,C,D,E$. If it used only two of those four letters they would have to be opposite in the cycle. At one of them both incident edges would give the same singleton pattern with that vertex, impossible. Thus it uses at least three letters. Each three-letter choice contributes two singleton contacts with the cycle and each four-letter choice none. Eight singleton contacts are required, so **all four use exactly three letters**.

Choose one of the two remaining degree-three vertices, say $BCD$ after renaming the cycle. It needs at least two degree-four partners containing $BCD$. Only $ABCD$ does so among those containing $A$. Any other such partner lacks $E$ as well by the three-letter conclusion. Both it and $BCD$ would meet $z=ADE$ just on $D$, impossible. This excludes $n\ge12$.

Finally the two large slots and the other twenty slots now contain at most $2\cdot11+20\cdot5=122$ vertices. This proves **$M\ge11$**, hence at least six tags, or at least $M-1$ tags with an exceptional face.

## Excluding normal span at most four

Let $H=\operatorname{conv}\{f_F\}$ for the normalized exposing forms chosen earlier. Its vertices correspond exactly to carriers. For a vertex of $X$, the incident carriers give the vertex set of a face of $H$, possibly empty or all of $H$. Remove the original vertices common to all carriers. The remaining parts of each color still obey all local midpoint and degree-pattern bounds above. In particular a class of size five contains at least two vertices of degree at least three, and a class of size six at least four. Here use the size-six argument from the coarse slot bounds, which required no assumption on $M$.

There are at least eleven vertices of $H$, so its dimension is at least two. In dimension two the remaining incidences have size at most two, so each class has at most four vertices. The common vertices number at most four by the plane cap and three independent normals. This would give $123\le4(32-M)+4$, impossible.

Suppose $\dim H=3$. Then the common vertices number at most two, since the normals span dimension four. Call a remaining vertex high if its degree is at least three. Its carrier set is exactly the vertex set of a facet of $H$. Each facet can be the label of at most four high vertices because its normals span dimension three. Euler's formula thus bounds their total by $8M-16$.

We show that every remaining class has size at most six. A larger class would consist entirely of high vertices. Select one representative for each of its distinct facet labels. These $s$ facets are pairwise intersecting. At any vertex $F$ of $H$ at most four selected facets meet. Indeed at an ordinary $F$ each selected facet through $F$ has at most two edge neighbors there, and every other contact gives a distinct private midpoint on $F$. Thus at most five meet. Five would require the full cyclic link of length five, and the pairs of nonneighbors could not be partitioned into two matchings. At an exceptional $F$, no two selected facets there can share an edge at $F$, since their midpoint would have an exact carrier pair involving $F$. Four such facets would give at least four private midpoint sites including a noncollinear triangle, again impossible.

Use the planar drawing argument of the 124 proof. Put one node in each selected facet on the boundary sphere and route the edge for each pair via a common vertex. Thicken the planar incidence graph into disks and strips. Use parallel lanes along each strip, ordered to connect the attachment points in each vertex disk as a subgraph of a convex clique on at most four points. Separate the lanes at their ends, keeping that order. Thus only fourfold contacts can produce crossings, at most one each, always between edges on four distinct facets. If $b$ counts fourfold contacts, the planar bipartite graph of those contacts and the selected facets gives $4b\le2(s+b)-4$ for $s\ge3$. Removing one edge per crossing gives $\binom s2\le3s-6+b\le4s-8$, so $s\le6$.

A label occurring at least three times can coexist only with a single other vertex in the class. Indeed three cross-midpoints with a different label are noncollinear, so their common contact must be the exceptional carrier. Every different label must meet the first only there. Two other vertices would give at least four cross-midpoints including a noncollinear triangle. Thus no multiplicity above two occurs in the putative large class.

Any two doubled labels must meet only at the exceptional carrier, by the sumset bound on their cross-midpoints. There can be at most two doubled labels. Indeed if three were doubled, the two vertices carrying the first label paired with all four vertices of the other two would give at least five private midpoints including a noncollinear triangle.

**No fourfold contact involves a doubled label.** Among the three other selected facets meeting a doubled one at a vertex $F$, at least one is not its edge neighbor. This requires two private sites on $F$ from the doubled label. Any edge neighbor there would require two sites on an exact pair involving $F$, impossible by the pair bound. But three nonneighbors would give at least four private midpoints including a noncollinear triangle.

If $s=5$ and the class has at least seven vertices, two labels are doubled. A crossing of the clique drawing needs four distinct undoubled labels, impossible since only three remain. This contradicts nonplanarity of $K_5$. If $s=6$ and any label is doubled, choose five others. Deleting any one of those five nodes still leaves a drawing of $K_5$ and hence at least one crossing. A crossing can survive only one of these deletions, since it involves four nodes other than the fixed doubled one. Thus at least five crossings are necessary, contradicting $b\le s-2=4$. This exhausts the possibilities and proves the size bound.

There remain at least $121$ vertices, so $121\le6(32-M)$ forces $M=11$. For each remaining slot of size $n$ there are at least $2n-8$ high vertices by the size-five and size-six estimates. Paired singletons contribute no difficulty. Hence the total is at least $2\cdot121-8\cdot21=74$, exceeding $8\cdot11-16=72$. This proves that **the normalized exposing forms span at least five dimensions**.

## Eleven carriers cannot all have one private site

Assume $M=11$ and each carrier $i$ has just one private site $q_i$. Its color occurs at no other lattice site, since their midpoint would be a second private site. Remove these eleven empty colors. There remain 21 ordinary slots and
$$
 \sum w\le 32\cdot11+8\cdot21-4\cdot123=28,
 \qquad w=D+8-4n .
$$
Call a slot large if $n\ge6$. The one-private estimates above apply without assuming $M=10$. Specifically a degree-one vertex has at most one partner, a degree-two vertex at most four, and at most three degree-two vertices can occur in a class because a doubled pair together with a different pair needs two private midpoints. In a large slot all degrees are at least three. The graph count gives at most six degree-three vertices and hence $w\ge2$. Any class containing a degree-three vertex has size at most thirteen by the fixed-triple estimate.

**Zero weight.** Sizes at most three have weight at least two. Size four costs at least one, and size five costs at least zero. Equality to zero requires three vertices of degree two and two of degree three. The three pairs cannot form a star, by the private count. They must be $AB,AC,BC$. Each of the two remaining vertices must contain all of $ABC$. Indeed it needs two of these carriers, and with just two it would give a second private midpoint with one of the original pair vertices. Consequently all three pairs have two exact-pair sites, using the midpoints between each pair vertex and the two triple vertices.

Write $R$ for the total number of nonvertex sites with exactly two carriers and $Z$ for the number of zero-weight slots. The latter inject into triangles of the simple graph whose edges are pairs with two such sites. In fact the vertex with pattern $AB$ is uniquely determined as $q_A+q_B-q_C$, using the three private midpoints. The graph has at most $\lfloor R/2\rfloor$ edges.

**Charging the colors of exact-pair sites.** These sites occupy none of the eleven removed colors. In any one color at most one such site can have a given pair, since a midpoint would give a third on that pair. Different pairs intersect, and three pairs in a star would require distinct private midpoints at its center. Hence their number $j$ in one color is at most three, with three necessarily a triangle.

* With one site on $AB$, each matching vertex meets $AB$ in $A$, $B$, or both. Each type occurs at most once, by taking the midpoint with the site and excluding the site itself. Thus $n\le3$ and $w\ge2$.
* With two sites on $AB,AC$ their midpoint is $q_A$. A matching vertex containing $A$ must contain both other carriers. Otherwise one of its midpoints would be $q_A$ and it would coincide with the other nonvertex site. At most one matching vertex contains $ABC$, by the exact-pair bound. A vertex without $A$ has to contain $BC$, with at most one such vertex by taking its private midpoint on $B$ with the $AB$ site. Thus $n\le2$. If both occur their degrees total at least five. If only one occurs its degree is at least two. In all cases $w\ge5$.
* With three sites on a triangle a matching vertex must contain at least two of the letters, hence all three by the preceding argument. Thus $n\le1$ and $w\ge7$.

In particular these colors are neither large nor of weight zero. Each costs at least $2j$ and at least $1+j$. Therefore
$$
 R\le14,\qquad
 28\ge 21-Z+R+\sum_{\rm large}(w-1). \tag{*}
$$
At most seven edges can supply triangles for the zero slots, so $Z\le4$. Indeed if some degree is at least four then at most three edges remain away from that vertex, allowing at most three triangles through it and one elsewhere. Otherwise each edge is in at most two triangles and $3Z\le14$. At most four edges permit at most one triangle, and at most two edges permit none.

Every large slot must have a degree-three vertex. Otherwise it costs at least eight, forcing $R\le Z$ by (*). As $Z\le4$, there could then be at most two graph edges, giving $R=Z=0$. But without any exact-pair sites a degree-two vertex has at most two partners, and in a large slot the distinct triple patterns meet only in singletons, so at most four triples occur. A repeated triple cannot coexist with any different triple in this case. Thus every slot costs at least two, impossible.

All slots now have size at most thirteen. There are at least three large slots since $2\cdot13+19\cdot5=121$. It follows from (*) that $R\le4+Z$. First $R\le8$, then $Z\le1$ gives $R\le5$, and finally $Z=0$ gives $R\le4$.

In a large slot with distinct degree-three patterns, each such vertex meets at most three others in singleton patterns, by the one-private assumption. If six triples occur then at least six unordered pairs of vertices meet in exact pairs. Each carrier pair occurs in at most two distinct triples by the midpoint bound, so these contacts require six different exact-pair sites. With a repeated triple there are already at most five degree-three vertices by the repeated-triple count. Hence $R\le4$ gives at most five degree-three vertices per large slot, increasing its minimum weight to three. Now (*) gives $R\le1$. Five distinct triples would require at least three exact-pair sites by the same count, and a repeated triple can no longer coexist with a different triple. Thus each large slot costs at least four. This contradicts $28\ge21+3\cdot3$ and proves the assertion.

### Consequence for the low-tensor case

Assume the hypotheses and conclusions of the removable low-tensor argument in [the tensor note](tensor-next.md), with $M\ge11$. That argument gives $M=11$ and one private site per carrier other than the low carrier $i$. In its notation the restriction of $f_iT$ to the two-space of the five other tags is a sum of the independent cubes $v_j^3$ times nonzero scalar multiples of the linear forms $\lambda_{ij}$ on that two-space. Indeed $f_i(v_j)\ne0$ for every active group. The five forms have distinct kernels there, so this restriction has rank two. The entire map already kills the low class, giving kernel dimension one. Two private sites of the low carrier would contradict independence of their classes. Hence all eleven carriers would have just one private site, which we have excluded. This eliminates the removable low-tensor case under the stated hypotheses.
