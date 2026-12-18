# A doubled triangle below a spatial projection costs at most 107

[Previous bound of 135](spatial.md#appendix-a-doubled-triangle-inside-a-rank-three-projection) · [Side notation](triangle.md) · [Local counts](tetrahedron.md#model-8-within-a-facet)

**Claim.** Suppose an admissible array in dimension six has $N>L(6)$, full rational projection of affine dimension three, and a further rational projection onto sites of $2\Delta_2$ spanning the plane. Then $N\le107$. This written argument uses the middle-nine input and the tetrahedral count. It has no new Lean verification.

## A local bound by gluing the four faces

An admissible array of affine dimension five and full rational projection of dimension three with **no nonconstant binary rational reading** has at most
$$
\max(51,X+22),\qquad X=L(4).
$$

Suppose the size is at least 52. The projected site, line and plane bounds are $4,9,X$. A doubled-triangle quotient costs at most 51. Each midpoint of size nine would leave at most ten labels on the two endpoints by the [middle-nine test](tetrahedron.md#two-tests-on-lines), making 52 impossible, and three midpoints of size at most eight give the bound. The [bounded-model covers](tetrahedron.md#no-active-facet-can-have-deficiency-two-or-more) leave just models 8 and 10. In model 10 the middle level is a doubled triangle with two free heights and costs at most 18 by the [specified projection bound](triangle.md#algebraic-formulation). Its apex costs four and its ground plane $X$.

In model 8 the [87 surviving tables](tetrahedron.md#model-8-within-a-facet) have site populations at most three, and each outer edge carries at least seven. Each face therefore has at least $52-10\cdot3=22$ labels, so is rational in lifted dimension at most four. The two residual heights on rational projected relations of any common edge have rank two. Otherwise the edge would lift to dimension at most two and carry at most four. Use two independent such values as a basis. Rationality of the two faces implies rationality in this basis of the height values on all projected relations of both faces. This follows by taking the kernel of projection in a rational basis of each face's column space. The same basis works across the whole tetrahedron by continuing across edges.

Modulo $\mathbb Q^2$ the heights on each face are consequently affine functions of the base. Each pair agrees all along its common edge since at least two sites occur there. In particular the predicted values at the four vertices agree even at a missing vertex. Interpolate those values. This gives a single affine correction making all heights rational, contrary to full rational projection dimension three.

At full rational rank two without a binary reading the planar classification gives a doubled triangle, and the same argument as above gives at most 51. Its site bound is nine. In either rank a nonconstant binary reading splits the array into two sets of size at most $X$. If the total is at least $X+21$ both layers are rational.


### A uniform bound of 50

In fact the local nonbinary bound is **50** in both ranks. In rank two the [edge gluing argument](spatial2.md#a-local-bound-in-affine-dimension-five) suffices. In rank three this follows from the [local model 10 calculation](spatial10.md#a-local-bound-of-50), the [local tetrahedral bound of 46](spatial2.md#a-facet-of-at-most-twenty-in-the-local-tetrahedron) and one short check on models 4 and 11. The other bounded models cost at most 50 by the [line covers](tetrahedron.md#bounded-models), and doubled-triangle quotients are excluded at 46 by the same edge gluing.

For either model 4 or 11 take the three lines and six singletons in its cover there. At 51 each line has nine, each singleton four and the common position of the two long lines zero since it is counted twice. In the displayed site orders enumerate entries zero to four summing to nine on each long line, imposing that zero and requiring the sum weighted by positions $0,\ldots,4$ to be divisible by three. On the short line use $144,333,441$. This gives 1728 tables in model 4 and 2016 in model 11. For every maximal collinear list of at least three model sites (take all sites on each line through a pair), require sum at most nine, and on a triple of sum nine require one of the same three patterns. None survives in either model. The long-line congruence is [Kryeziu, Lemma 4.1](https://arxiv.org/pdf/2612.26343#page=15), using an integral primitive parameter along the line. All the triples here are equally spaced.

## The two smaller sides

Suppose $N\ge108$. Put $Y=L(5)$, so $X\le\min(33,(N-1)/4)$, $Y\le(N-1)/2$. Use the [side counts](triangle.md#counts-and-the-middle-section) with four height coordinates over the specified triangle. We have $x_i>a_i$, $x_i\le X$. A midpoint above 18 forces $h_i\ge4$ and one above 20 forces $h_i=5$. Three terminal sides would specialize simultaneously, so some side has rank at most three.

At any corner of size at most nine the two adjacent midpoints sum to at least $(N+1)/2-9$, so each is at least $(N+3)/4-9>18$. Such a corner must be opposite the only nonterminal side. Otherwise all corners have at least ten labels and span all four height directions. In either case each side has lifted dimension five.

Suppose two sides B and C have rank at most three. Then all corners are large and
$$
 a_A\ge N-Y-36\ge19,\qquad
 s_B+s_C=N+a_A-x_A\ge (5N+3)/4-36.
$$
On either of these sides a nonconstant binary reading cannot be constant on the whole corner $a_A$, since it has full height rank and no nonconstant binary affine function exists on the three base levels. Splitting that corner into two affine three-dimensional sets would give $a_A\le18$. Thus both sides have at most 50 labels, impossible since $(5N+3)/4-36>100$ for $N\ge109$. For $N=108$ use $X\le26$ to get $s_B+s_C\ge108+19-26=101$ as well.

## Two terminal sides

Relabel so A and B have rank at least four and C is nonterminal. Then $x_C\le18$ and any small corner is opposite C.

**Both terminal ranks four, or one rank four and a small corner.** In the first case both midpoints cost at most twenty, so
$$
 s_C=N-a_C-x_A-x_B\ge N-57>50.
$$
In the second $s_C\ge N-9-X-20>50$. Both estimates exceed $X+21$. Thus C has a binary reading with rational layers. The two terminal sides contribute at most two hyperplanes, and C contributes its coefficient space of dimension one or two. Three subspaces admit simultaneous rational coordinates by the [three-subspace result](four.md#step-1-separate-the-target-into-summands). Specialization of these sets and the rational layers excludes the array.

**A has rank five, and B has rank five or all corners are large.** For $h_C=3$ use the [spatial appendix](spatial.md#appendix-a-doubled-triangle-inside-a-rank-three-projection) from its rank-three case. If both terminal ranks are five, the two full corners on C put both rational covectors of C into the global intersection, whose dimension is only one. For B of rank four all corners are large and the two-dimensional complement to the common reading inside B complements the coefficient space of C. The fixed-data argument there handles even four maximal supports.

For $h_C=2$ the two extreme corners on C have full height rank. The interval argument in that appendix gives two binary layers. Indeed the average of the two nondegenerate integral extreme intervals has length at least one and is contained in the closed middle section, whose interior misses the integers. Therefore it is exactly a unit interval with integral ends. The middle labels need not occupy both ends.


The mass satisfies $s_C\ge N-17-2X>36$. If B has rank four, the stronger $s_C\ge N-17-X-20>38$ holds. A layer with no middle labels needs no separate test, since its extreme levels are already covered. Each other layer is terminal or has lifted dimension four and full rational rank two, in which case it has at most 18 labels. Indeed a middle label forces a rational reading beyond the three-level parameter. Thus at most one such weak layer occurs. If B has rank four and a weak layer occurs, the other layer is rational by its size.

Represent coefficient spaces by their projective annihilators as in the [layer argument](triangle.md#ranks-4-4-2-and-5-4-2). All marks lie in the plane annihilating the global height reading, which is the binary direction on C. This holds also for B of rank four, since the global reading restricts to it. Each terminal layer and B contribute at most one point apiece. With no weak layer there are at most three points, always rationalizable. A weak layer contributes a line in the plane and at most two points on that line by the interval test on its own middle section. Its extreme tests are covered by A and B. At most one other point remains, from B or the other layer. Normalize up to three points on the line and extend a basis, using any outside point for the extension. Simultaneous specialization again covers all comparisons. This final contradiction proves the claim. $\square$
