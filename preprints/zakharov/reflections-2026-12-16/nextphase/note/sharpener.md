# Projecting equal displacements and allowing shared sites

This is a written refinement of the [hexagon parity argument](hex.md) in the 123-vertex setting. It has not been formalized. The first two lemmas are independent of the tensor argument. The final application concerns normal rank five with no three distinct tags collinear.

## Equal displacements

Suppose a rational unit configuration in affine dimension at most four contains $B$ distinct pairs $v_i,v_i+d$ with one fixed nonzero displacement $d$. Then **$B\le9$**.

Indeed the pairs project to distinct points modulo the line of $d$, since three collinear vertices are impossible. The projected points constitute a unit configuration. Recall the equivalent subset test. On no subset of at least two points can a strictly positive average equal a signed integer affine combination of those same points. A violation puts such a lattice point in the relative interior of the subset hull, hence in the relative interior of the smallest face of the original hull containing the subset, contradicting the face condition. Conversely the subset test guarantees extremality and the face condition.

Suppose the projected test fails, with strictly positive weights $p_i$ on the offending subset and integers $h_i$, both summing to one. Then
$$
 \sum_i h_i v_i-\sum_i p_i v_i=t d.
$$
If $t=0$, the bottom representatives themselves violate the subset test. If $t\ne0$, replace $p_i$ by $(1-\delta)p_i+\delta h_i$ for sufficiently small $\delta>0$. The new weights are still strictly positive and have the same projection. Choose $\delta$ so that the new discrepancy $(1-\delta)t$ is nonintegral. Shift the signed average by an integer multiple of $d$ to reduce this discrepancy to $t'\in(0,1)$, using the difference of the points of any included pair. Distribute each new positive weight on its pair in proportions $1-t',t'$. This contradicts the subset test on all those pairs. The projected configuration has dimension at most three, giving the asserted cap of nine.

Apply this to a carrier with two private sites $q,r$. Use the notation of [the private graph](eleven.md#counting-private-midpoints-twice-at-a-vertex). A double at a vertex $x$ gives the pair $2q-x,2r-x$ with displacement $d=2(r-q)$. Distinct doubles give distinct pairs. Hence $B\le9$ on this carrier.

If one private color is matched by a vertex, translate $q$ to zero and interchange the names if necessary so that the matching vertex is $d=2r$. Each double gives three vertices $v,-v,v+d$. No path has four vertices by the plane cap with the matching vertex, so distinct doubles give disjoint triples. If $d$ belongs to the linear span of the vectors $v$, zero is in the relative interior of the convex hull of all the $\pm v$ and remains so after adjoining $d$ and the $v+d$. It is also the signed affine combination $(-v)+(v+d)-d$. This contradicts the subset test. Thus, whenever a double exists, $d$ is outside that span. The $2B$ vertices $\pm v$ have affine dimension at most three. Consequently $B\le4$. With two matched private colors no doubles are possible, by the plane cap.

In the notation of [the hexagon budget](hex.md#parity-slots-and-the-budget), the bounds for $s=0,1,2$ are now $9,4,0$. The original special-slot estimate therefore gives
$$
 B-P\le16/3.
$$

## The exceptional pattern and the rank

In normal rank at most five with $M>5$, the exception $\epsilon$ of the hexagon budget is always zero. Indeed the five indicated normals $f_i$ have witnesses $x_i$ with $f_i(x_i)>0$ and every other one of the five vanishing. Hence these five forms are independent and form a basis of the normal span. Each other normal $g$ then has strictly positive coefficients $g(x_i)/f_i(x_i)$, summing to one by normalization. This contradicts its being an exposed vertex of the hull of normalized normals.

## When two double carriers share a pair site

Here every carrier has one or two private sites, and the number $a$ with two is at most three. Call the latter double carriers. Each pair of them still has at most one exact pair site by the [two-face interpolation bound](eleven.md). We now allow that site. Use the ordinary-slot notation $n,D,w,e,u,H,b,\epsilon$ from [the hexagon budget](hex.md#parity-slots-and-the-budget). We claim
$$
 n+2e+\tfrac23u\le1+w+\tfrac23H+b+\epsilon+\tfrac13+\delta
$$
with nonnegative corrections of total at most
$$
 \sum\delta\le
 \begin{cases}
 0 & a\le1,\\
 4/3 & a=2,\\
 13 & a=3.
 \end{cases}
$$

We check exactly the changes to the ordinary-slot proof. Two distinct lattice points in a color have intersecting carrier sets, with the intersection equal to the carrier set of their midpoint. Three distinct points give three distinct midpoints. Two against two give at least three distinct cross-midpoints.

### Slots with pair sites

For one pair site of this color, say on $AB$, only $u=1$ changes. As before each vertex meets exactly one of $A,B$ and at most two vertices meet each side.

At $n=3$ let $x,y$ meet the site on $A$ and $z$ on $B$. The original argument works for $D\ge8$. If $D\le7$, one of $x,y$, say $x$, has degree two with pattern $AC$. Both $y,z$ contain $C$. The two contacts with $z$ are private on $C$, since $y,z$ have total degree at most five and each has a letter absent from the other. Hence $A,C$ are double carriers, $b\ge1$, and $x,y$ have a pair midpoint on $AC$, giving $H\ge1$. At $D=7$ this suffices, and at $D=6$ allow correction $2/3$. In the latter case the two vertices $x,y$ have the same pattern $AC$.

At $n=4$ both $A,B$ must be double carriers. The two vertices on each side share a further letter since otherwise they and the pair site give a triangle of private midpoints. If $a=2$, every vertex has degree at least three. Indeed one of degree two with letters $AC$ would need the two opposite vertices to meet it privately on $C$, a third double carrier. Hence $D\ge12$. For $D\ge14$ no further argument is needed. At $D=12,13$ at least one side consists of two triples, and at $D=12$ both do. Each such side gives a pair contact unless its two triples are identical. In the latter case each opposite vertex meets them on both of their letters other than the side letter, since those other carriers are not double. This gives four cross-pair contacts. Thus $H\ge2$ at $D=12$ and $H\ge1$ at $D=13$, sufficient.

If $a=3$ at $n=4$, simply allow correction $3$ for this color. To verify this, a degree-two vertex with letters $AC$ forces both opposite vertices to contain $C$, and its own partner contains $C$ too. Thus $H\ge1$ and $b\ge1$. The value $D=8$ is impossible, since then all four cross-midpoints would be private on the same letter $C$, requiring at least three such sites. At $D\ge9$ we have $w\ge1$, and the allowance suffices. With all degrees at least three it is more than sufficient. This correction occurs at most once per pair $AB$ of double carriers, since the pair site on $AB$ is unique.

With two pair sites of this color, on $AB,AC$, the only change is the case $u>0$ with two vertices $x,y$. Both vertices contain $BC$ and miss $A$, and $B,C$ are double carriers. Their contacts with each fixed pair site are private on its respective letter $B$ or $C$. For $D\ge6$ the original proof works. At $D=4,5$ the vertices have a pair midpoint on $BC$, so $H\ge1$. A correction of $4/3$ suffices since $w\ge4$. The triangle of three pair sites needs no modification.

The corrections at $e=1,n=3$ and $e=2$ together occur at most once per pair of double carriers. In each such case there are two vertices $x,y$ whose midpoint is the unique pair site of that pair. For each of the two double carriers there is a fixed point in this color giving private midpoints with both $x$ and $y$ on that carrier. Thus $x-y$ is determined up to sign as twice the difference of the two private sites there. The midpoint and this difference fix the unordered vertex pair and hence its color. This proves the total bound from these cases, including $3(3+4/3)=13$ at $a=3$.

### Slots without pair sites of their color

For $n\ge4$, two copies of a degree-two pattern $AB$ now allow exactly two further vertices, one meeting the copies only on $A$ and the other only on $B$. Indeed three vertices containing both letters would give three distinct pair midpoints. Two against two on either side would give three private midpoints. Thus $n=4,w\ge0,b\ge2,H\ge1$, sufficient without correction.

Without repetition, three degree-two patterns must again form a triangle $AB,AC,BC$. If a further vertex contains just two of its three letters, say $AB$, then $A,B$ are both double carriers by the private contacts with $AC,BC$. Those latter two vertices each contribute a double. At $n=4$ use $w\ge0,b\ge2,H\ge1$ as above. At $n=5$ the degree-two count in the original proof still works, since each such vertex requires two pair contacts or doubles in total, and no pair contact between distinct degree-two patterns is counted twice.

The new possibility $n=6$ with a degree-two vertex $x$ requires its two carriers $A,B$ to be double carriers, two partners meeting $x$ on $A$ alone, two on $B$ alone, and one partner $y$ containing $AB$. If there are $j=2,3$ degree-two vertices, each accounts for two doubles and one pair contact. These pair contacts are distinct since the degree-two patterns are distinct. Thus $w\ge2-j$, $b\ge2j$, $H\ge j$, more than sufficient. If $x$ is the only degree-two vertex then $w\ge1,b\ge2,H\ge1$. Only $w=1,b=2$ needs attention. Here $y$ is a triple and has to meet each of the four other partners beyond their common letter $A$ or $B$, since each has already met $x$ privately on that letter and no extra double is available. These are four more pair contacts. Larger $n$ with a degree-two vertex are impossible.

For minimum degree at least three, the repeated-triple argument is unchanged. A proper pair intersection with a doubled triple still requires two single-private carriers. In the distinct-triple argument let $v$ count doubles at the fixed triple vertex. Now $v\le3$, and the pair capacities $g$ are bounded by $6,4,3,3$ for $v=0,1,2,3$, respectively. Thus $n\le1+(3+v)+3+g\le13$ in all cases. The rest of the [analytic argument](hex.md#only-degrees-at-least-three) uses only this bound, the inequalities $s-v\le3,t\le3$, and the contact count $g+st\le H+b-v$. None of these requires a prohibition of pair sites between double carriers. This proves the claimed correction bounds.

## Incidence thresholds

Write $D_{\rm tot}$ for the sum of carrier sizes, and $E_0$ for the number of exceptional slots. Summing the refined inequality and using the same matching cancellation as in the hexagon proof gives
$$
 123\le(32-M)+D_{\rm tot}+8(32-M)-492+
 E_0+\frac{32-M-a}{3}+\frac{16a}{3}+\sum\delta.
$$
At normal rank at most five we have $E_0=0$. Thus:

* For $M=13$, $a\le2$ is impossible even at $D_{\rm tot}\le416$, since the right hand side is at most $95+17/3+32/3+4/3=338/3$.
* For $M=13$, $a\le3$ is impossible at $D_{\rm tot}\le401$, since the right hand side is at most $80+16/3+16+13=343/3$.
* For $M=14$, $a\le2$ is impossible at $D_{\rm tot}\le433$, since the right hand side is at most $103+16/3+32/3+4/3=361/3$.

In all three statements an exact pair site between two double carriers is allowed.

## Application to normal rank five

Assume the [simultaneous lift](rank-five/four-carriers.md) and the [restriction on individual annihilators](rank-five/obstruction-rank4.md#a-restriction-on-annihilating-forms). Use the private relative-interior markers, tags and notation of [the tensor note](tensor-next.md). Assume the normal span $N\subset V^*$ has dimension five and write $N^\perp=\mathbb Q z$. Assume no three distinct tags are collinear. Each group has at most two normals, and if there are two, the annihilator $K_i$ of its tensor is precisely their span. This follows from the restriction on individual annihilators, which does not require the normals to span all six dimensions. We do not assume any lower bound on tensor rank at singleton groups.

As in [the full-rank argument](sparse.md), group support counts the tags on which some normal evaluates nontrivially. Put
$$
 W=\operatorname{span}\{v\in V:|\operatorname{supp}(v)|\le2\},
 \qquad E=W^\perp,\qquad k=\dim E.
$$
Then $\mathbb Qz\subset W$ and $E\subset N$. We claim **$k\ge3$**. In particular, at most four groups can restrict nontrivially to $W$.

The lower bound $M\ge13$ is given by [the general incidence inequality](eleven.md). A basis of $W/\mathbb Qz$ can be chosen from the indicated sparse vectors, so the sum of group ranks after restriction is at most $2(5-k)$. Originally that sum was $M$. Thus $k=0$ is impossible.

For $k=1$ at least five groups lose a rank upon restriction, so their spans all contain the line $E$. That line kills the entire lift since it kills the tensors at at least three independent tags. Every doubled group then has rank at most one upon restriction since its two normals already span $K_i$. Every nonzero group is thus represented by one coordinate in the four-dimensional sparse space $W/\mathbb Qz$. The [block count](tensor-next.md#removing-the-group-deletion-hypothesis-in-codimension-one) applies verbatim to this coordinate space. In detail, split off the coordinate axes, and on the rest use connected components of the graph of vectors supported on two coordinates. A component on $t$ coordinates has rank $t-1$, by a spanning tree and absence of an axis. A rank-one block contains at most two original normals since three independent normals cannot project proportionally modulo the line $E$. A block of rank $r\ge2$ has at most $2(r+1)\le3r$ originals. If no normal is in $E$ this gives at most twelve in total. If a normal is in $E$, no two others can project proportionally, giving at most $1+4+2=7$ by the same count. Both bounds are impossible.

Now let $k=2$. A group is active if some normal restricts nontrivially to $W$. At most two normals lie in $E$ by three-normal independence. At least eleven normals outside $E$ thus occupy at most six active groups. There are exactly six active groups, and $M=13$ or $14$. The three sparse basis vectors modulo $z$ therefore have disjoint supports, each consisting of two groups. At least five active groups have two normals outside $E$.

No normal kills the entire lift, since a distinct doubled group already has its annihilator spanned by two other normals. Thus no carrier has three private sites, by independence of any three such classes. A double carrier with normal $f$ at tag $i$ has $fT$ of rank one, since this map kills two independent private classes. Write $fT(s)=\lambda(s)C$ with $C$ a nonzero cubic. Each normal acting nontrivially on $C$ has its tag killed by $\lambda$, by symmetry. The tag $i$ is killed as well. Thus all vectors obtained by contracting $C$ twice are supported on at most two groups, with $i$ one of the allowed groups.

If $C$ is not a multiple of $z^3$, some such vector has nonzero projection in $W/\mathbb Qz$. Its support must be one of the three disjoint pairs, necessarily containing $i$. In particular a normal in the partner group $j$ acts nontrivially on $C$. Then $f$ kills the tensor at $j$, and $j$ cannot be doubled since its two normals would already span $K_j$. If the tensor there has annihilator dimension at least three, no normal of another group can annihilate it by the individual restriction. Otherwise at most one foreign normal can annihilate it by three-normal independence. There is at most one singleton active group, so at most one double carrier with $C$ not a multiple of $z^3$.

Consider the space
$$
 B_0=\{h\in N:hT(s)\in\mathbb Q z^3\ \text{for every }s\}.
$$
It has dimension at most two. Indeed at each of the five or more groups with two normals outside $E$, evaluation in this line gives a kernel in $B_0$ of dimension at least $\dim B_0-1$ inside $K_i$. This excludes $\dim B_0\ge4$. At dimension three it would give $K_i\subset B_0$ for all these groups. But their normals project onto all three independent coordinate directions on $W/\mathbb Qz$, and a doubled group among them gives a nonzero element of $E$ in their span by taking a difference after rescaling. Thus they span dimension at least four, again impossible. At most two original normals belong to $B_0$.

Consequently $a\le3$. If $a=3$, a singleton active group is required. Then $M=13$, exactly two normals are in $E$, and at least one paired axis has four normals outside $E$. Together with the two normals in $E$ these four span a three-space. After normalization they give a convex hexagon. The [hexagon incidence estimate](hex.md#a-hexagon-of-normals) gives $D_{\rm tot}\le177+7\cdot32=401$. The thirteen-carrier bounds above now exclude both $a=3$ and $a\le2$.

For $M=14$ every active group has two normals outside $E$, so $a\le2$. Write $x$ for the total sizes of the two carriers whose normals lie in $E$. Each of the three paired axes supplies a hexagon as above with those same two normals. Hence
$$
 D_{\rm tot}\le\min(384+x,531-2x)\le433,
$$
where the two bounds agree at $x=49$. The fourteen-carrier estimate excludes this case as well, proving $k\ge3$.

This application leaves $k\ge3$ in normal rank five and the cases with collinear tags.

## Continuing in rank five, codimensions three and four

Keep the rank-five and no-three-collinear hypotheses of the last section. In these counts $M$ is allowed to exceed fourteen. The proof of the sharpened incidence bound only used the upper bound fourteen to limit the number of $\epsilon$ exceptions. They are absent altogether in normal rank five. Hence for $a\le3$ with all private counts at most two, we have
$$
 D_{\rm tot}\ge\frac{949+28M}{3}-5a-\sum\delta
 \ \ge\
 \begin{cases}
 305+28M/3 & a\le2,\\
 (865+28M)/3 & a\le3 .
 \end{cases} \tag{2}
$$
Independently of private counts the [general slot sum](eleven.md#slot-inequality-and-summation) gives
$$
 137 D_{\rm tot}\ge36632+1346M. \tag{3}
$$

We record a more general bound on the normals in $B_0$. If an original normal $g$ belongs to $B_0$, every tag from a different carrier has annihilator dimension at most two. Indeed in the contrary case the individual annihilator restriction puts the marker $q$ and the vertices in its lifted expression in a subspace of dimension at most three, so there are at most four original vertices in that expression. But the contraction by $g$ would express $q^3$ through their cubes and $z^3$, since $g(q)>0$. The latter vector $z$ cannot be proportional to $q$, as $g(z)=0$. In the quotient by the marker, each line contains at most two projected vertices counted with multiplicity, by the line cap, and possibly the projection of $z$. There are at most five vectors altogether. Rado–Horn partitions them into three independent families, and the product of the three separating linear forms is a cubic contradiction.

In particular $B_0$ contains at most two original normals. Otherwise every tag is high, meaning $\dim K_i\le2$, and $\dim B_0\ge3$. At dimension at least four its kernel of evaluation at any tag already has dimension at least three. At dimension three a normal outside $B_0$ exists since $N$ has dimension five. At its tag this normal and a two-dimensional evaluation kernel in $B_0$ again contradict the high-rank bound.

Write $L$ for the number of normals outside $E$ and $h=M-L$. In either codimension considered below, the active groups will occur in disjoint pairs on the sparse basis vectors, all doubled except possibly one. Whenever no normal annihilates the whole lift, the cubic argument of the preceding section then applies unchanged. All carriers have at most two private sites, at most two doubles come from $B_0$, and at most one further double can occur if there is a singleton active group. A normal annihilating the whole lift is impossible as soon as there are two doubled groups, by three-normal independence at a distinct doubled group.

### Codimension three

Here $L\le8$, since there are at most four active groups. The $h\ge5$ normals in $E$ form a polygon after normalization. The [polygon count](hex.md#a-hexagon-of-normals) gives
$$
 D_{\rm tot}\le123+9h+32L=123+9M+23L.
$$
Indeed $t$ vertices incident to the whole polygon leave at most $9-t$ more on each of the $h$ edges, and all other polygon incidences are single. Comparison with (3) forces $L\ge7$. There are therefore four active groups, on two disjoint pairs, at least three of them doubled. If $L=8$ all four are doubled, so $a\le2$ and $D_{\rm tot}\le307+9M$. If $L=7$ then $a\le3$ and $D_{\rm tot}\le284+9M$. Both violate (2) since $M\ge13$.

### Codimension four

Now $L\le4$, so $h\ge9$. The normals in $E$ have rank at least three, and if they have rank three the polygon argument just given is already impossible. Thus they form a three-dimensional polytope after normalization. Write $D_E$ for their total incidences with original vertices.

We use two estimates
$$
 D_E\le230+8h,\qquad
 \Delta=230+8h-D_E\ \ge\ (145-11h)/2 .
$$
For the first, let $t$ be the number of original vertices on all $h$ carriers. Each other incidence set among these carriers is an empty set, a vertex, an edge or a facet of the three-polytope. If a facet has $d_F$ corners, the count $x_F$ of original vertices with exactly that facet as incidence set among the $h$ is at most $4-t$, by the triple cap. Put $\delta_F=4-t-x_F$. Let $\eta$ be the summed shortfall from two at original vertices with fewer than two incidences among the $h$. Euler gives $\sum_F(d_F-2)=2h-4$, so
$$
 D_E=246+t(h-2)+\sum_F(d_F-2)x_F-\eta,
 \qquad
 \Delta=t(h-2)+\sum_F(d_F-2)\delta_F+\eta .
$$
For an edge between facets $F,G$, at most $9-t-x_F-x_G=1+t+\delta_F+\delta_G$ original vertices have exactly this edge as incidence set, by the pair cap. If the polytope has $e'$ edges and $f'$ facets, counting original vertices gives
$$
 123\le 4 f'+e'+t(1-f'+e')+\sum_F(d_F-1)\delta_F+\eta
 \le 11h-22+2\Delta .
$$
Here $1-f'+e'=h-1\le2(h-2)$, $e'\le3h-6$, $f'\le2h-4$ and $d_F-1\le2(d_F-2)$. This proves the estimates.

Consequently $D_{\rm tot}\le230+8M+24L-\Delta$. Comparison with (3) forces $L\ge3$. The single sparse axis modulo $z$ involves two active groups, at least one doubled. If $L=4$ both are doubled, $a\le2$, and (2) gives
$$
 305+28M/3\le326+8M-\Delta .
$$
This is impossible at $M\ge16$ and at $M=13,14,15$ by $\Delta\ge(145-11(M-4))/2$.

If $L=3$ and no normal kills the entire lift, then $a\le3$, and $(865+28M)/3\le302+8M$ is impossible at $M\ge13$. The same bound applies if a normal kills the lift but has just one or two private sites. Indeed all other doubles have rank-one contractions and obey the same bound, with the zero contraction already counted among the two possible normals of $B_0$. Thus the only surviving case here would have a carrier with at least three private sites, whose normal annihilates the entire lift. Its group is the unique doubled group, as otherwise a distinct doubled group gives a contradiction.

## The exceptional carrier in codimension four

Let $J$ be that exceptional carrier. Its normal belongs to $B_0$. Every other carrier with two private sites also has its normal in $B_0$. Indeed its cubic, if not proportional to $z^3$, sees the singleton active group. But then it annihilates the tensor at that group together with its normal and the normal of $J$, three independent forms, contrary to the bound on annihilator dimension at every other tag in the presence of a normal of $B_0$. Thus there is at most one other carrier with two private sites.

The following parity estimate applies more generally in normal rank at most five, in the presence of one exceptional carrier $J$ and at most one other carrier with two private sites. In particular it also applies if a normal annihilates the whole lift for another reason, provided these private-count hypotheses hold. We use the exceptional-site facts and the count $c$ of extra private contacts on $J$ in [the general proof](eleven.md#private-contacts-on-the-exceptional-carrier). On ordinary slots we claim
$$
 n+2e+\tfrac23u\le1+w+\tfrac23 H+b+c+\tfrac13 . \tag{4}
$$

Here are the adjustments to [the hexagon proof](hex.md). With pair sites in the color the argument is unchanged, since no pair site can contain $J$. In particular the third letter $C$ needed in the small-degree contradiction with one pair site cannot be exceptional since there is a pair midpoint on $AC$.

For $e=0$ use [the small-slot analysis](eleven.md#small-ordinary-slots-without-pair-sites). At $n\le2$ either the color is a singleton or both vertices have degree at least one, so $w\ge2$ at two. At $n=3$ two vertices of degree one force $c\ge3$ and $w\ge-1$. A single degree-one vertex gives $w\ge1$ and $b+c\ge1$. At $n\ge4$ a degree-one vertex forces $n=4,w\ge2,c\ge2$.

Repeated degree-two patterns at $n\ge4$ would require two ordinary double carriers by the two-against-two argument above, as an exact pair cannot involve $J$. For $n=4,5$ with at least two degree-two vertices, let $j$ be their number, two or three. Each needs $n-3$ contacts beyond one private partner per letter. Pair contacts at these vertices are distinct since the patterns are distinct. Hence $H+b+c\ge j(n-3)$ and $w\ge8-n-j$. For $n=4,j=3$ this gives $w\ge1$ and $H+b+c\ge3$, already sufficient. Substitution gives (4) for the other choices too. At $n=4,j=1$ use $w\ge3$. At $n=5,j=1$ we have $w\ge2$ and $H+b+c\ge2$. Only $w=2,b=c=0$ needs more. The degree-two pattern $AB$ then has two partners containing $AB$ and one meeting it on each letter. The partners containing $AB$ are triples. Each must meet the $A$-only partner beyond their common letter since it already met the degree-two vertex privately on $A$. Thus $H\ge4$. At $n=6$ a degree-two vertex can only involve $J$, since there is at most one ordinary double carrier. The [six-vertex analysis](eleven.md#six-vertices-with-a-degree-two-vertex) gives $w\ge2,b\ge1,c\ge2$, sufficient. No larger slot can contain a degree-two vertex.

With minimum degree three, discard vertices of degree at least five as in the [analytic argument](hex.md#only-degrees-at-least-three), retaining the original counts $b,c$. With no degree-three vertices, delete vertices having extra private partners, at a cost of at most $b+c$ vertices. The degree-four argument with one private partner per carrier applies and $\epsilon=0$ by normal rank. With a repeated triple there are at most five degree-three vertices. For three or more copies this is the repetition bound of [the general proof](eleven.md#large-slots-with-degree-at-least-three). For two copies, if the triple contains $J$ there are at most two further triples meeting it on $J$ alone and at most one by any other proper intersection. The two remaining letters allow either a single ordinary double carrier, or the pair of two single-private carriers. Without $J$ there are at most three further triples as before. Each of at least $n-4$ vertices meeting a doubled triple in a proper subset gives two pair contacts or an extra private contact. Thus $2H+3(b+c)\ge3(n-4)$ suffices.

Finally for distinct triples replace $v$ in the hexagon proof by the total number of extra private partners at the fixed triple vertex, including those on $J$. We still have $n\le13$ by the partner bound in the general proof. We have $s-v\le3$, $t\le3$ and $g+st\le H+b+c-v$ in the notation there. Indeed a partner meeting the fixed triple on one letter has already used a first private contact on that letter. Each further such contact with a containing partner is charged separately to its extras, even if there are two of them. The rest of the argument is unchanged with $b+c$ in place of $b$. This proves (4).

For the exceptional carrier the general proof bounds the total extras by $32$. There are no pair sites of its private colors. On its special slots write $P=1+w-n$. For collinear private sites the one remaining special slot has $P\ge9,5,1$ for zero, one, two matching vertices respectively, while the total extras are at most $32,10,0$ in those three cases. For three noncollinear sites there are two remaining special slots. Each empty, singleton, same-color two-vertex or combined-singleton slot has $P$ at least $9,5,5,1$ respectively, since two matching vertices in the same color have $D\ge6$ by [the private-color calculation](eleven.md#slot-inequality-and-summation). At most one combined-singleton slot occurs. Thus in every case $\sum c-\sum P\le26$, summing over ordinary slots for $c$ and only the exceptional carrier's special slots for $P$.

Summing (4) as in (2), the one possible ordinary double carrier contributes at most $16/3-1/3=5$ after removing its slot from the count of ordinary slots. Hence
$$
 D_{\rm tot}\ge(949+28M)/3-31>302+8M
$$
for $M\ge13$. This rules out the last codimension-four case.

## Remaining case

In normal rank five with no three distinct tags collinear, these arguments force $W=\mathbb Q z$, equivalently $k=5$. In particular every two tag groups can be deleted while retaining normal rank five. Every contraction of the lift by three forms in $N$ is zero. Indeed mixed contractions by two normals from distinct groups lie in $\mathbb Q z^2$, by the triple identity and the definition of $W$. A triple from a single group also gives zero by expressing one form through the other groups. Consequently
$$
 T(S)\subset z^2\operatorname{Sym}^2 V.
$$
This is a residual algebraic possibility, and the arguments here do not exclude it.
