# Exclusion of the cube with six face centers

[Spatial setup](spatial.md#setting-and-inputs) · [Earlier cube bound](spatial2.md#model-3-the-cube-has-at-most-105-labels) · [Specialization](triangle.md#rational-specialization-and-supports)

**Theorem.** An admissible algebraic array in dimension six with $N>L(6)$ and full rational projection of affine dimension three cannot project into model 3. We use the [written middle-nine lemma](tetrahedron.md#two-tests-on-lines), the lower-dimensional inputs of the spatial note and a finite population check described below. This is a written proof without new Lean verification.

The main relation uses the two diagonals on each square. Take the sum of the red vertex heights minus the sum of the blue vertex heights, modulo rational values. **Adding this discrepancy on any two opposite faces gives the same vector.** This transfers rational readings from one side of the cube to the other even when the two faces have no labels in common.

## Faces and their readings

Use the [cube indexing](spatial.md#model-3-admits-at-most-112-labels) with red vertices $r_1,\dots,r_4$ and opposite blue vertices $b_1,\dots,b_4$. The face $ij$ has opposite pairs $r_i,r_j$ and $b_k,b_l$ for the complementary indices $k,l$. Its opposite face is $kl$. Write $p$ for the projected positions and $u\in K^3$ for the heights, with $K=\overline{\mathbb Q}$. All lattice points in the model are its vertices and face centers.

Select on each face the center and all complete occupied opposite pairs, taking all labels at those sites. Omit the set unless the center and at least one complete pair are present. These sets cover every comparison using more than one projected site. Indeed its integral projected mean is a face center. A positive representation gives equal total weight to the two sites of each opposite pair. A signed representation requires the center itself, since it has a half-integral coordinate in abstract unit cube coordinates while all vertices have integral coordinates there. Each selected set is active by averaging these representations and using a center label on the signed side.

Let $m$ be the larger of the two sums of opposite vertex populations on a face, and $q$ the center population. A selected set has the following types.

* $R$ if $m+q\ge21$. Its entire restriction is rational. With a single complete pair use the heavy-line result. With both complete use the [straddled-line test](spatial2.md#terminal-restrictions-and-binary-levels) since the two other vertices straddle the diagonal.
* $T$ if $m+q\le20$ and the set is terminal, meaning that its lifted affine dimension exceeds its full rational projection dimension by at most one. This includes smaller rational sets.
* $U$ otherwise. The same line tests at nineteen give $m+q\le18$.

Use $Z$ for an omitted set. In the line tests a diagonal of at least nineteen is necessarily complete.

As in [the specialization argument](triangle.md#rational-specialization-and-supports), let $V_I$ be the evaluation row space including constants on labels $I$ and $B_I=V_I\cap\mathbb Q^I$. Define
$$
C_I=\{c\in(K^3)^*:c u|_I\in K B_I\}.
$$
Its codimension is the deficiency, and $C_I\subseteq C_J$ for $J\subseteq I$. A single height basis making the selected spaces rational allows simultaneous rational specialization preserving their rational readings. On a terminal set this also preserves every rational reading on every subset. We can impose any additional rational linear equations and finitely many nonzero minors witnessed by the original heights in that basis. In particular we can retain on a rational restriction the full space of lifted column dependencies and its rank.

### The primary reading on a U face

Activity forces at least one extra rational reading beyond the projection on this face. There are only three further rows, so the deficiency is exactly two and there is just one such reading $s$ modulo the projection. Its height covector spans the line $f=C_U$, where the subscript denotes the selected set on this face. Normalize the image under $s$ of integral projected relations to $\mathbb Z$ and subtract one center label's value. This is possible since those relations span the rational projected kernel and $s$ is independent of the base. Signed values over the center now give all of $\mathbb Z$.

The attainable readings over the center using all labels positively form a nonempty open interval missing $\mathbb Z$. Openness follows by perturbation along a projected relation on which $s$ varies. Its closure contains every center reading and every convex representation at that position, by mixing with one all-positive representation. Translate by an integer to put this closure in $[0,1]$. Thus $q\le8$, since each of the two integral levels at the center lies in an affine plane of heights and costs four. On any complete diagonal the two vertex ranges have sum at most two by the midpoint test. Each range is integral. A population of five forces range at least one, and nine forces at least two since each level costs four. In particular no complete pair may have nine at one vertex and at least five at the other.

For $t=0,1$ occupied at the center let $J_t$ be the union of the positive supports over the center at reading $t$. This includes every center label at that reading. Averaging gives a positive representation on the whole set. The reading $s$ is affine in $p$ on $J_t$ since perturbing along any projected relation must leave an endpoint fixed. Thus $f\subset C_{J_t}$. If $J_t$ has exterior labels then it is active by a signed center label. With only two further directions available it is terminal. Its space is full or a plane through $f$. If there are no exterior labels, use any subset of a rational hollow square of the required size in the remaining two coordinates at that level.

Keep the primary reading and these terminal endpoint sets. They cover every comparison over the center, since the signed reading is integral and the positive representation requires a center label. All tests involving a single cube vertex will be accounted for separately.

## Population check

If there are no $U$ faces and at most three $T$ faces, the marks to normalize are at most three planes. With one $U$ and at most one $T$ they are a line, at most two planes through it and one further plane. These can always be made rational. For two distinct endpoint planes their intersection already gives the primary line. Otherwise there are at most three subspaces, covered by the [three-subspace fact](four.md#step-1-separate-the-target-into-summands). Call these cases simple.

The following enumeration counts vertex tables and assignments of types. A center population is optimized independently on each face, so the counts include assignments that need not be realized. Use columns $(B,x)=(97,24),(101,25),(105,26)$ for $97\le N\le100$, $101\le N\le104$, and $N\ge105$ respectively. Indeed $N\ge\max(97,4L(4)+1)$, so the line bound in the first two columns is at most $x$. In the third, twenty-six always suffices for a diagonal by the middle-nine test.

1. Enumerate the four pairs of populations $(r_i,b_i)$ in decreasing lexicographic order, allowing ties. Each entry ranges from zero to nine. Require $\sum r_i\ge\sum b_i$ and $\sum (r_i+b_i)\ge43$, since the six centers cost at most 54. Interchanging colors and simultaneously permuting indices are symmetries. Do not quotient further in case of ties.
2. On each face try $q=0,\ldots,9$. Require $m+q\le x$ and if $q=9$ require $m\le10$. If $q=0$ or no complete pair is present, allow just $Z$. Otherwise allow just $R$ for $m+q\ge21$, and allow $T$ for $m+q\le20$. In the latter case allow also $U$ if $m+q\le18$, $q\le8$ and neither pair has a nine opposite a population of at least five.
3. For each allowed type on each face retain only the largest such $q$. Take one allowed type per face and require that the vertex total plus the six retained numbers be at least $B$. For speed, reject as soon as using the largest remaining numbers even without type restrictions would fail. Count each vertex table and ordered six types once.

The nonsimple cases never have a $Z$ and have at most one empty vertex. In the table each two-letter word gives the types of an opposite pair of faces, in either order. The three words can occur in any order.

| Types | 97 | 101 | 105 |
|---|---:|---:|---:|
| Simple | 667177 | 163704 | 30696 |
| Nonsimple, one missing vertex | 182 | 0 | 0 |
| $RR,RR,UU$ | 116 | 0 | 0 |
| $RR,RT,TU$ | 1081 | 0 | 0 |
| $RR,RU,RU$ | 6325 | 114 | 0 |
| $RR,RU,TT$ | 1216 | 0 | 0 |
| $RT,RT,RU$ | 15782 | 42 | 0 |
| $RT,RU,RU$ | 1468 | 0 | 0 |
| $RU,RU,RU$ | 14 | 0 | 0 |
| $RT,RT,TT$ | 2200 | 0 | 0 |
| $RT,RU,TT$ | 271 | 0 | 0 |
| $RU,RU,TT$ | 4 | 0 | 0 |
| $RT,RT,TU$ | 31 | 0 | 0 |
| $RT,TT,TT$ | 9 | 0 | 0 |

Here are the additional checks on the same loops. For each face use only the vertices in its complete pairs, and none on a $Z$ face. A vertex of population at least five is large.

* In every case a vertex used by any $U$ face is used by some $R$ or $T$ face, except at the common corner of the three $U$ faces in $RU,RU,RU$.
* In every nonsimple case the $R$ faces form a nonempty connected graph, joining faces sharing a used large vertex. With one missing vertex their union uses all seven occupied vertices, and each $T$ or $U$ face uses just one complete pair.
* With every vertex occupied in a nonsimple case, each other face shares a large vertex with an $R$ face, with just one exception. In $RT,TT,TT$ the face opposite the unique $R$ does not meet it. In these nine tables every vertex has at least four labels and the vertices of $R$ have at least seven.

For the simple cases the first check finishes the proof by specialization as above. A site used by no selected set can always be filled independently from a rational hollow three-dimensional configuration of size nine.

## Rational coordinates and private centers

For a set of labels $I$ let
$$
G_I=\{c\in (K^3)^*: c u+\phi(p)\text{ is rational on }I
             \text{ for some affine }\phi\text{ over }K\}.
$$
These are precisely the covectors taking rational values on the height images of rational projected relations. Their $K$-span is $C_I$, since every rational row in $B_I$ can be written using a height covector and a projected correction, and the covectors giving projected rows alone are included. If evaluation on these relations is injective, rational independence in $G_I$ implies $K$-independence by the rationality of those evaluations.

In a nonsimple case choose a height frame using three independent differences at a large vertex of one $R$ face. Such differences exist since a plane carries at most four. On that face the heights on all rational projected relations now have rational coordinates. Indeed the full column dependencies form a rational space, so the coefficients expressing any such image in the chosen basis are rational, by solving the corresponding linear equations modulo those dependencies. At a shared large vertex the same applies to a basis of differences there. By the graph check this rationality transports to every $R$ face in this single frame. In particular $G_R=\mathbb Q^3$ on each, using row coordinates for covectors. On a face meeting this collection at a large vertex, $G_I$ is contained in $\mathbb Q^3$ by evaluating at that vertex, and its dimension over $\mathbb Q$ equals $\dim_K C_I$. In particular its mark is rational.

### Matching a private center after specialization

The exterior of a selected set consists of its labels at vertices. Its center labels are private. We use two consequences of [matching on a rational exterior](spatial2.md#postponing-a-terminal-endpoint).

**Whole face.** If the exterior is a rational restriction, we can omit all marks from this face. In the simultaneous specialization keep the lifted dependencies and rank on its exterior. Separately specialize the face retaining the same exterior dependencies and rank. A $T$ face uses its terminal test. A $U$ face uses its primary and the two endpoint sets. These admit a common basis because the possible proper planes contain the primary line. In either case include the rational exterior as a selected set.

The two rational realizations of the exterior have the same lifted dependencies over the projection. Thus an invertible rational change of the three heights followed by adding affine functions of the projection matches them. Indeed the bases of projected relations map to height vectors with the same relations in the two realizations. Identify their spans, extend the map to the whole height space, then absorb the remaining affine difference on the projected sites. After applying this transformation on the whole face copy only its private center labels. Its comparison tests are preserved and all other faces are unchanged.

**Endpoints.** Suppose the primary line of a $U$ face is rational in our frame. Suppose also that for its exterior $E$ the space $C_E$ contains a rational plane $P$ containing the primary line. We can complete both endpoints in the same frame. Indeed for any endpoint with exterior labels, either $C_{J_t}$ is full or equals $P$, or it is a distinct plane. In the first two cases select that endpoint set. In the last case the coefficient space of the exterior of $J_t$ contains both planes and is full, so that exterior is a rational restriction.

In this last case match just the two complementary height coordinates at the endpoint. Specifically, in the simultaneous specialization retain the primary reading of the entire face. We can require that evaluation of a rational generator of the primary line be affine in the projection on the exterior of $J_t$. This is a rational linear constraint witnessed before specialization. In a separate terminal specialization of $J_t$, choose coordinates making the primary line and $C_{J_t}$ rational and impose this affine condition on all of $J_t$. Retain exterior dependencies and rank in both specializations. The primary coordinate contributes nothing to the rank there, so the same matching argument applies in two complementary heights. Copy the private labels at this endpoint in those two coordinates only, retaining their primary values from the simultaneous specialization. Since $s$ equals the original rational row on the face after a projected adjustment and rescaling, and is affine on $J_t$, the terminal tests still hold. The two levels have disjoint private labels, so the operations are independent.

An exterior is rational whenever its coefficient space is full, even if its actual heights in the current frame are not rational. The construction uses the dependencies of the exterior to handle precisely this distinction.

This proves the missing-vertex case. Every vertex of any remaining exterior belongs to the $R$ collection. With only one complete pair, the projected relations of that exterior are generated by within-site differences, all rational in our frame. Apply the whole-face construction on every $T$ and $U$ face.

## The six discrepancies

Assume from now on that all vertices are occupied. At each choose one height vector as representative. For a face $F$ define
$$
D_F=u_{r_i}+u_{r_j}-u_{b_k}-u_{b_l}\pmod{\mathbb Q^3}
$$
using these representatives. Write $F'$ for its opposite face. Then
$$
D_F+D_{F'}=\sum_i (u_{r_i}-u_{b_i})\pmod{\mathbb Q^3}=D
$$
for each opposite pair. A rational covector belongs to $G_{E_F}$ on the exterior of a face exactly when it kills $D_F$ and gives rational values on all within-vertex differences there. These differences together with the one displayed relation generate all its projected relations. In particular $D_F=0$ on $R$ faces.

We will repeatedly exclude a common nonzero rational covector of all six spaces $G_F$. Such a covector gives values modulo $\mathbb Q$ on the eight vertices that are independent of the representatives and affine on every face. These values are affine on the cube. Interpolate on a vertex and its three neighbors, then use square identities on the three adjacent faces to determine the three next vertices, and one remaining face for the opposite vertex. The centers agree as well by the affine prescription on each face. Lifting the four interpolated values from $K/\mathbb Q$ to $K$ and subtracting the resulting affine correction gives an extra global rational reading. Its nonzero height coefficient is impossible for full rational projection dimension three in lifted dimension six.

Except in the final case $RT,TT,TT$, all $G_F$ are rational spaces in the chosen frame. They have dimension three on $R$, at least two on $T$, and one on $U$. Choose the three opposing pairs of faces as coordinate directions and label the faces in each direction by zero and one. It suffices for each $U$ face to find a rational covector independent of the primary in its exterior space. This supplies the rational plane in the endpoint construction.

### At least one RR pair

Now $D=0$ and every vertex is on an $R$ face. A $U$ face opposite $R$ has zero discrepancy, so every rational covector works on its exterior. A $U$ face opposite $T$ inherits at least two exterior covectors from that $T$, since the two discrepancies are negatives. For two opposite $U$ faces, their two primary lines work on both exteriors. If the lines coincide, the table gives $RR,RR,UU$, so there is a common global covector, impossible.

### Three R faces at one corner

This covers $RT,RT,RU$, $RT,RU,RU$ and $RU,RU,RU$. The remaining three faces meet at the opposite corner, the only vertex outside the $R$ collection. Their discrepancies are all $D$. Each of their spaces $G_F$ therefore works on the exteriors of all three faces. Indeed the only further within-site differences to test are at their common vertex. Their sum has dimension at least two, since dimension one would give the forbidden common covector.

In $RU,RU,RU$ the common vertex also needs a single-site test. Its coefficient space contains this sum, so is full or the rational plane it spans. The vertex is thus terminal with a rational coefficient space and can be selected at the same time.

### Two R faces and an opposite pair of T faces

Write the three pairs as $R,A$ and $R,B$ and $C_0,C_1$ with $C_i$ of type $T$. Here $A,B$ name faces of either type $T$ or $U$. Their discrepancies are both $D$. The only vertices outside the $R$ collection are the ends of the common edge of $A,B$. Both exteriors admit the rational space
$$
G_A+G_B+(G_{C_0}\cap G_{C_1}).
$$
Indeed the intersection kills $D=D_{C_0}+D_{C_1}$ and works at both ends of the edge. It has dimension at least one. If the displayed sum had dimension one then the same covector would work globally. So every $U$ in this case has the required second covector.

### Two RT pairs and a TU pair

Write the pairs as $R,A$ and $R,B$ and $C,F$ with $A,B,C$ of type $T$ and $F$ of type $U$. The space
$$
(G_A+G_B)\cap G_C
$$
works on the exterior of $F$. It kills $D$ and $D_C$, hence $D_F$, and works at the end of the common edge of $A,B$ on $F$. All other vertices there are in the $R$ collection. This space has dimension at least one. If it supplies no direction beyond the primary, then $G_A+G_B$ must have dimension two, so $G_A=G_B$. The primary then belongs to $G_A,G_B,G_C$ and gives an impossible common reading.

## One R face and five T faces

Let $M$ be the face opposite $R$, and call the remaining pairs $B_0,B_1$ and $C_0,C_1$. The four side spaces are rational in the chosen frame. For the exterior $E$ of $M$ consider
$$
H=(G_{B_0}\cap G_{B_1})+(G_{C_0}\cap G_{C_1}).
$$
This space lies in $G_E$. Both intersections kill $D=D_M$ and work at every vertex there. Each intersection has dimension at least one.

We need only consider $C_M$ a proper plane. If $C_E$ is full, use the whole-face construction. Otherwise $C_E=C_M$ by inclusion, so if $\dim H\ge2$ the plane $C_M$ is rational.

Suppose $\dim H=1$ and let $h$ generate it. All four side spaces contain $h$ and opposite ones are distinct planes, since each intersection has dimension one. Some adjacent pair must therefore be distinct. At their common vertex on $M$ all height differences are rational in the chosen frame, since the two side spaces span the rational dual. There are at least four labels at that vertex by the table check. Choose two independent differences there, possible by the affine line cap two. Evaluation on them gives a rational map $P$ of rank two on the dual height space.

If $P$ has rank one on $C_M$, the plane is the inverse image of a rational line. Indeed $C_M$ is spanned by $G_M$ and $P$ takes rational values on that set. Otherwise $P$ is injective on $C_M$. Now $h\in C_E=C_M$ and $P(h)$ is rational. Two independent generators from $G_M$ have independent rational images. Solving the two rational equations shows $h\in G_M$. This again supplies the forbidden global reading.

Thus all retained spaces in every case are rational in one height basis, and each postponed center can be matched independently. The resulting rational admissible configuration has $N>L(6)$ labels in dimension at most six, a contradiction. This excludes model 3. $\square$
