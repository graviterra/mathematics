# Four comparisons on prescribed directions

**A finite rational model using full exterior algebras cannot lower the worst squared error below 1/2 by giving different directions different scores.** Four particular pairs of frames suffice. Within this theorem the numbers of directions, orders and scoring functions may differ between points. We require neither symmetry between the points nor a matrix-independence hypothesis.

Take the tensor product of finitely many full exterior algebras of rational vector spaces, called slots. In each slot assign each nonzero three-bit point a subspace with a fixed basis. Assume the subspace at each point is disjoint from the sum of the three spaces on any binary line avoiding it. A line has labels $x,y,x+y$ with $x,y$ distinct nonzero vectors.

For a given point take a centered, variance-one function of the inclusion bits of its basis positions in all slots. The bits in the full exterior algebra are independent and fair. Assume that in any bases extending the prescribed point bases these scores display the same upper cuts. A sufficient condition is that the function is nondecreasing in each bit. Indeed changing the complement can only introduce additional active positions in a nonzero wedge term, and the inverse change gives the reverse inclusion. For each binary frame the three lists in each slot extend simultaneously to a basis. Use the sum of their scores for its total. Compare two totals by the mean squared difference in a common splitting of their flags.

## The four tests

Write $x,y,z=1,2,4$ in binary notation, $d=x+y$, $e=x+z$, $f=y+z$, $g=x+y+z$. The strings are unordered lists of three points.

| Test | Frame containing 1 | Frame containing 7 |
|---|---|---|
| 0 | 124 | 724 |
| 1 | 134 | 754 |
| 2 | 125 | 723 |
| 3 | 126 | 726 |

In one slot write $X,Y,Z,D,E,F,G$ for the corresponding subspaces. Map $G$ into the four quotients by the spans of the left column. This joint map is injective. Indeed a vector in its kernel can be written $v=x_0+y_0+z_0$ with components in $X,Y,Z$. In tests 1–3 the outsider to the line through 7 must contribute zero, leaving

$$
v\in (D+Z)\cap(E+Y)\cap(F+X).
$$

Its component in $Z$ in the first pair must be $z_0$ because $Z$ misses $X+Y+D$. The other two components are forced in the same way. Adding the three remainders gives $2v\in D+E+F$, disjoint from $G$. Work over the rationals, so $v=0$. Swapping $1$ with $7$ and $3$ with $5$ is a binary change of basis and proves the opposite assertion for $X$ and the right column.

The four images of each chosen basis vector, placed in their separate quotient coordinates, sum to its image in the product. Keep one summand per vector while retaining independence. At each step at least one summand lies outside the span of all the other current vectors. Thus the original positions of 7 partition into four sets, each independent modulo its assigned left frame. The positions of 1 have a corresponding partition modulo right frames. [Lean proof on prescribed bases](lean/TetraStereo/Combinatorics/FrameCover.lean)

## Paying for both sides of a comparison

In each slot let $L,R$ be the two frame spans for one test. Extend the assigned independent positions on the left to a basis of the image of $L$ modulo $R$ using positions of the left frame. Likewise extend the assigned positions on the right. The two lists of chosen vectors together span a space $U$ complementary to $L\cap R$ in $L+R$. Complete with unused vectors outside the sum.

Pass to the associated grading by number of wedge positions in $U$, one slot at a time. The graded space of each intersection injects into the intersection of the graded spaces. The two marginals stay fixed and joint upper tails can only increase. Expanding the scores as constants plus positive weighted cut indicators proves that squared distance can only decrease.

One basis on the left uses all its original frame vectors, the chosen right positions and the unused vectors. It splits the grading. In the quotient the retained left positions give a basis of the remaining frame space. Interchange left and right for the other description. The graded comparison splits over independent fair masks $b,c$ on the chosen left and right directions. Its left total $H_b$ depends on $b$ alone and its right total $K_c$ on $c$ alone, in addition to the remaining factor.

As in the [interpolation calculation](../four-directions/RESEARCH.md#why-a-nonlinear-score-cannot-beat-it), all $H_b$ live in a fixed basis and all $K_c$ in another. Applying the flag interpolation inequality first to one list and then the other gives

$$
\mathbb E_{b,c}d^2(H_b,K_c)
\ge \mathbb E_b\Vert H_b\Vert^2-\Vert\bar H\Vert^2
+\mathbb E_c\Vert K_c\Vert^2-\Vert\bar K\Vert^2.
$$

Here the bar averages coordinate scores in each list's fixed basis. Each difference is precisely the expected conditional variance from resampling the chosen positions. The three scores on either side use disjoint positions, so their conditional variances add. Resampling just the assigned positions of 1 and 7 can only reduce the two losses.

For each of 1 and 7 these four assigned groups cover all of its bits. The four losses sum to at least its variance. For instance expand in products of independent centered signs. Resampling a group loses the squares of all coefficients touching the group. Every nonconstant term is counted at least once. Thus the four test errors sum to at least two. The largest is at least **1/2**. The [rational example](../four-directions/FOUR.md) attains this bound with exact matrix independence.

This proof uses independent masks in the full exterior algebra. [Correlated weight sectors](SECTORS.md) require a different argument and a larger list of comparisons.
