# A ternary matching obstruction to 123 vertices in dimension five

[Further deduction at 122](BOUND121.md) · [Checked matching for selected labels](MATCHING.md) · [Alternative weighted argument](weighted/weighted-palette.md) · [Conditional 116 bound](weighted/exceptions.md)

**Proposed written bound, 16 December 2026.** We obtain 42 ≤ L(5) ≤ 122 using the written inputs below. The independently kernel-checked interval remains 42 ≤ L(5) ≤ 123. This note is a research draft. Its inputs include two external preprints and earlier written arguments, and the new reduction has not been verified end to end in Lean.

Why use a third of a segment? Two vertices can have identical coordinates modulo three. In that case their two trisections are lattice points. Moving a vertex to such a point can only remove carriers from its list. We can use these points to find a different residue for every vertex and leave room for the private sites too. Near half of the 243 residues, each additional residue forces two more vertices onto **every** carrier with a unique private point. At equality, those vertices would be too symmetric for cubic interpolation.

[Proof status and exact Lean interface](FORMALIZATION.md) · [Kernel replay](../REPLAY.md)

## Inputs and conventions

Take a putative 123-element unit configuration X, in its generated lattice. Use all lattice points in its convex hull. A carrier is a nonsingleton maximal support of such a point. It is the vertex set of a face and has a lattice point in its relative interior. A nonvertex lattice point is private when carried only by that face. A vertex with a singleton maximal support is on no nonsingleton carrier. For the intersection rule one includes the singleton supports as well.

* Use the caps 2, 4, 9 and 32 in affine dimensions one through four, including [Peng and Wu, Theorem 1.1](https://doi.org/10.5281/zenodo.25066650). The earlier [four-face argument](../nextphase/note/rank-five/four-carriers.md) and [incidence argument](../nextphase/note/incidence-next.md) use the interpolation method of [Wu and Peng](https://doi.org/10.5281/zenodo.25068162). We use their consequences as specified below.
* At most one carrier has three or more private sites. If there are at least four on one carrier, they lie on a chord through two original vertices. The number of nonvertices carried by exactly A and B is at most three minus the larger of the two private counts truncated at three.
* The [incidence budget](../nextphase/note/eleven.md) gives at least 13 carriers. Write M for their number. The [private-color refinement](oneprivate.md) gives at least one carrier F with exactly one private site q.

A point is admissible here if it is an ordinary lattice point expressible as a convex combination of X with denominators powers of three. The color of a lattice point is its binary residue. A private color is the color of a private site. If a point and a private site have equal color, taking their midpoint shows that the point is on that carrier. Unless it is the private site itself, the point is a reflection of the private site in a different private site there. In particular no two carriers share a private color.

## Constructing the palette

First apply the [matching lemma](palette.md) to the original vertices outside private colors. We use the rooted-forest version, keeping the root of each clean class as itself. Each chosen point represents one original vertex, belongs only to carriers containing its owner, and is admissible. The chosen residues avoid all private sites.

For each carrier A let t be the number of original vertices with one of its private colors. We now select at least t+1 distinct residues there. Denote the number chosen by t+1+e(A). Each selected point is either private to A or assigned to a distinct one of those t vertices such that each carrier containing the point also contains that vertex. Assign the remaining vertices of these colors to distinct selected private sites on A. This leaves exactly 1+e(A) private sites as additional points, by the count. For a carrier with just one private site this leaves its unique point as an additional point. We always select the private sites first, up to three if there are more. All selected points have a private color of A. Their residues cannot clash with the choices for another carrier B. In fact open trisections of two such points of identical residue have, between them, both endpoint colors and the same carrier pattern, hence are on both A and B. This forces both endpoints to be on both A and B. If either endpoint is private that is impossible. For the other cases we check disjointness explicitly below.

**One private site.** It is alone in its color. Select it. Here e(A)=0.

**Two private sites q,r.** All possible additional points in these colors are x=2q−r and y=2r−q. The sites q,r are alone in their ternary residues by trisection. For a point distinct from x with its residue, its open trisection having x's color must be r, so this point can only be y. Thus when t>0 take one original extension as well. If t=2 the two sites are the trisections of the two vertices and e(A)=0. If t≤1 then e(A)=1.

**At least three private sites on a line.** All matching original vertices are on the line, so t≤2. The private points include three consecutive lattice points on the line by the intersection rule. These give three different residues, hence e(A)=2−t. When t>0 this is an ordinary carrier in [the slot argument](slots.md).

**Three noncollinear private sites.** Write them as q₁,q₂,q₃. The three have distinct binary colors, since a midpoint of two cannot be the third. Their ternary residues are affinely independent. A repetition would give private trisections on a line. A ternary line would give a private centroid distinct from all three. Each original vertex of these colors is one of the six extensions xᵢⱼ=2qⱼ−qᵢ for i≠j, with t≤4 by the plane cap. Its residue is −qᵢ−qⱼ. The three unordered pairs give different residues, none equal to a private site residue.

For each original extension xᵢⱼ use its own residue if available. The only other selected points outside this group are admissible representatives from nonprivate colors or the other carriers' private sites and their selected original extensions. We already saw that the two-private carriers' selected extensions can share a residue only with the reciprocal extension of the very same carrier, of the other private color there. Private sites on another carrier cannot clash by the intersection rule above.

If xᵢⱼ collides with a representative z outside private colors, its trisection (xᵢⱼ+2z)/3 has color qᵢ. If it equals qᵢ then z=xⱼᵢ, a private color, impossible. It must therefore equal xᵢₖ with k the third index. In particular z=3qₖ−qᵢ−qⱼ. Use xᵢₖ instead. It is admissible and every carrier containing it contains its owner. This replacement cannot itself clash with a representative z′ outside private colors. That would require z′=3qⱼ−qᵢ−qₖ and xᵢⱼ would be strictly between z and z′. It also cannot clash with the other private groups, as above.

Keep one owner per distinct resulting residue. Two owners with the same first index cannot choose the same extension since a replacement is a strict convex combination, never an original vertex. Thus every residue serves at most two owners before discarding duplicates. If any duplicate occurs both reciprocal extensions are admissible. Their trisections give two private points with power-of-three convex denominators. Neither can be an original midpoint. Indeed if v is a convex average of old vertices with denominator m odd and also the midpoint of u,w, then
$$
 v=mv-\frac{m-1}{2}(u+w)
$$
is an integral affine representation on the union of those labels. Averaging the positive representations violates the unit condition. This proves the ordinary contact restriction of [case 3](slots.md). Pair sites on A are impossible in this case. There are three private colors with at most four old vertices, exactly as required there.

We have selected at least 3+⌈t/2⌉ residues, enough for t+1. With no duplicate we have e(A)=2. In particular if e(A)<2 this carrier is ordinary.

## The last two cases

Put E=∑ e(A). The size of the palette is k=123+M+E. At the unique private site q of F the involution r ↦ −q−r of the ternary five-space has one fixed point and 121 two-element orbits. The palette contains q and therefore at least k−122 complete pairs. The two points in each pair have integral centroid with q. The centroid has only carrier F, hence equals q. Both points belong to F and are opposite about q. Neither can be a private point of a different carrier. In particular the endpoints use distinct owners in F.

* If M+E≥16 this requires 34 vertices on F, impossible. If M+E=15, [the saturation argument](saturation.md) excludes the 32 required endpoints. In this argument the only possible substitutions by nonprivate points within the private-color groups are in the one noncollinear triple, hence at most four.
* If M+E≤14 then M=13 or 14. Every carrier is ordinary for the [slot argument](slots.md) except possibly one genuine two-private carrier when M=13. Indeed the collinear case with no old vertex on the line and the noncollinear case with no duplicate each cost two extra residues. Each two-private carrier without two old matching vertices costs one. The ordinary case requires M≥15, and with one genuine two-private carrier M=13 is still impossible.

This exhausts the cases. The proposed exclusion of 123 requires no restriction on the combined rank of the supporting forms, and no collinearity assumption on the quartic classes. It leaves the exact value open.
