# Why 138 ternary residues cannot fit

This is a written argument at 123 original vertices using the [representative lemma](palette.md). It assumes the [four-dimensional cap of 32 and cubic interpolation input](../nextphase/note/rank-five/four-carriers.md#statement-and-inputs). Lean checks the count and contradiction for the [star construction with explicit budgets](../lean/TetraStereo/Combinatorics/TernaryRouting.lean#L46). Supplying those budgets from the geometric inputs remains a written argument. The argument needs just one carrier with a unique private site and imposes no rank condition on the full family of exposing forms.

## Hypotheses on the chosen points

Suppose the following lattice points of the hull have all been chosen with distinct residues modulo three.

* Each original vertex x has one representative p(x). Every carrier containing p(x) also contains x. For vertices outside private binary colors use the construction in the [representative lemma](palette.md), with any rooted trees.
* Additional points are private sites. Include the private site of each carrier having exactly one such site. The number of additional points at other carriers is unrestricted.
* Among vertices of private binary colors, at most four are represented by **different, nonprivate** points. There is no bound needed on how many are represented by private sites. In particular, if changes to different nonprivate points are confined to the private colors of one carrier with three noncollinear private sites, the bound follows automatically. The matching vertices all lie in the plane of those sites by taking midpoints, and the plane cap is four.

We prove that there are at most **137** chosen points. With M carriers and 1 + E_G additional private points for each carrier G this gives M + ∑ E_G ≤ 14.

## All 32 positions are needed

Fix a carrier F with a unique private site q. No point other than q among the additional points can be on F. The map r ↦ −q−r on the 243 residues has one fixed point q and 121 disjoint pairs. Among k chosen residues including q, at least k−122 pairs have both members chosen.

For each such pair represented by u,v the centroid (q+u+v)/3 is an integral nonvertex. Its carrier pattern equals the intersection of the three patterns, so it is private to F. Consequently u,v both lie on F and u+v=2q. Moreover each of u,v is alone in its residue among **all** lattice points of the hull. Replacing u by any other lattice point of its residue would give another integral private centroid on F, violating uniqueness.

Both points in each pair represent distinct original vertices on F. The cap of 32 forces k ≤ 138. Suppose k = 138. At each carrier F with a unique private site, all 32 original vertices on F have to participate. In particular the representative of **every** vertex on F lies on F, is alone in its residue, and is not private. Indeed a private site on F would be q, which is already among the additional points.

Every residue of every lattice point of the hull now occurs among the chosen residues. Otherwise adjoining one missing residue would force seventeen pairs through q, requiring 34 representatives on F besides q. Only 32 original labels and the single added point are available, a contradiction.

## Which representatives can differ from their vertices?

Consider a rooted tree of clean vertices with one common ternary residue. Each nonroot representative has pattern contained in the intersection of the vertex's pattern and its parent's. Thus if any member is on F, so is its parent whenever it has one. Continuing to the root puts that root on F. Its representative is the root itself, so its residue is isolated. The tree therefore consists of this one vertex. Every clean vertex on F is represented by itself.

For the binary colors removed in the pair-site step, the only possible change is from a vertex x to a pair site r in the same binary color, on carriers A,B each having a unique private site. By the preceding exhaustion of residues there is a chosen point p with the residue of x. We show that p=x, so the original point itself is still present regardless of which label represents it.

If p differs from x, put z=(x+2p)/3. This is an integral point of the same binary color as x and r. It must belong to A or B, since otherwise (z+r)/2 would be an integral nonvertex without a carrier. As z is a positive combination of x,p, this puts p on A or B. But p then has to be alone in its residue by saturation there, contradicting x. We conclude that every original replaced at the pair-site step is itself still a chosen point. In particular every such original on F occurs as a geometric endpoint of an opposite pair through q, since every chosen point on F other than q participates.

## Cubic contradiction

At least 28 of the 32 distinct endpoints through q are original vertices. All original vertices on F outside private colors occur by the previous paragraphs. Among private-color vertices on F, all but at most four are represented by themselves, since representatives there cannot be private. Thus at least twelve opposite pairs consist entirely of original vertices.

These 24 vertices have affine dimension four by the nine-vertex cap in dimension three. Their cubic evaluation rows are independent by the rank-four interpolation input for more than twenty vertices. In coordinates centered at q, summing the two rows in an opposite pair kills all odd degrees. Thus twelve pair sums are supported on the constant and the ten quadratic monomials, which is impossible for sums of disjoint pairs of independent rows. The [Lean proof](../lean/TetraStereo/Combinatorics/TernaryEven.lean) needs only full support of every nonzero cubic relation on the whole face. Twelve pairs use 24 of 32 labels, so a relation on these pairs would have a zero coefficient on an unused label. This proves the bound.

## Independent alternative without cubic interpolation

In the [private-color construction](README.md#constructing-the-palette), all changes from an original vertex to a different representative use **nonvertices**, and all nonprivate changes within the private-color groups lie on the single carrier J with three noncollinear private sites, if it exists. Under these additional facts we can replace cubic interpolation in this last step by elementary finite geometry.

No vertex changed at the pair-site step could itself occur among the chosen points, since all changed representatives are nonvertices. We just proved that it would have to occur. Thus none is changed there. Every nonvertex among the 32 endpoints on F must consequently lie on J. In particular no opposite pair can consist of two nonvertices, since then q would also lie on J.

The centrally symmetric hull of the endpoints contains no lattice points other than the endpoints and q. Indeed for any lattice point p in this hull different from q, its reflection 2q−p also lies there. Their residues differ from q's by the isolation of q. Both residues are chosen by exhaustion, and they form an exchanged pair, so both points are the actual chosen endpoints by isolation.

Choose one vector u = x−q from each opposite pair of original vertices. There are at least twelve such vectors, nonzero and distinct up to sign modulo three. The linear space parallel to F has dimension at most four. Its lattice directions modulo three have rank at most four, since independence modulo three implies rational independence. No three of the selected projective directions are collinear. If they were, sign choices would give three distinct vertices x,y,z with integral centroid p. If p=q then, writing a,b for any opposite original pair, we have q=x+y+z−a−b. This integral affine representation and the average of the two positive representations on the union violate the unit condition. Otherwise p and its reflection in q are both nonvertices, being centroids of three distinct original vertices. By the preceding paragraph they would form an opposite pair of nonvertices, also impossible.

Finally, in a projective plane over the field of three elements a set without three collinear points has at most four elements. Five points would force every line through each one to be a secant, since each point has just four lines through it. A sixth point outside the set would then partition the five into pairs by lines through that point. In projective three-space the four planes through a secant therefore have at most two further points each, bounding the set by 2 + 4·2 = 10. This contradicts twelve and proves the alternative.
