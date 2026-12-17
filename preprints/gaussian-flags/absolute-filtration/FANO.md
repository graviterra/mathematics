# The regular Fano obstruction for exact linear flags

**Result.** A two-sided system of regular Fano flags, of any positive common multiplicity, exists over a field K exactly when K has characteristic two. This rules out a class of finite rank constructions that would lift binary filtrations to the rationals by duplicating the grades. It leaves open other spectra, non-pointwise constructions and limits.

## Motivation

In the proposed [filtration axioms, Definition 4.1](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11) take three fair binary coordinates. Their seven nonzero linear readings form the points of the Fano plane. Their two-dimensional spans are its seven lines. Every binary basis identifies the same experiment with three independent bits, after relabeling the eight outcomes. Sums on the subcollections correspond to taking the information on their spans.

A tempting model takes the splitting of a basis into grades and realizes the same pattern simultaneously over every field. There is a direct obstruction in a regular block. The hypotheses on the block are extra assumptions. They do not follow from the axioms for a general normalized dimension lattice.

## The flags

Label points and lines by 1 through 7, interpreted as nonzero three-bit vectors. Point i lies on line j when their scalar product vanishes modulo two. A flag is an incident pair. Two flags (i,j) and (p,l) are opposite if i is outside l and p is outside j. A star consists of the three flags at a point or the three on a line.

For m positive, let each flag f carry m-dimensional spaces A_f inside V and B_f inside its dual.

1. In each star, any two A spaces span the same space of dimension 2m, and likewise for B.
2. Evaluation on A_f by B_g is perfect when f and g are opposite and zero otherwise.

There is no bound on the dimension of V beyond that needed to contain the spaces.

## Normalizing the upper stars

At each vertex v of the incidence graph one can choose isomorphisms from a common m-space E onto the three incident A spaces, summing to zero as maps into V. Indeed the kernel of the addition map on the direct sum of the three spaces projects isomorphically onto each summand. The choice is unique up to common precomposition at v.

Along a flag f from point i to line j these choices differ by a transition g_f in GL(E). More explicitly, if the chosen isomorphisms at the ends are a_if and a_jf, set a_if = a_jf g_f. Reverse traversal uses the inverse. The transition along a walk is their ordered composition.

Fix a bottom flag h. Its eight opposite flags form an eight-cycle. This also follows by deleting the points on its line and the lines through its point, leaving a simple bipartite graph with four vertices on either side, each of degree two and no four-cycle. Project all local maps to the dual of B_h by evaluation. At each vertex of this cycle exactly two maps remain nonzero, both isomorphisms, and they are negatives of one another. Therefore the transport around the cycle is the identity.

Here all these cycles together force trivial transport. Normalize the transitions on the following spanning tree to the identity by changes of frame at vertices.

* Use every edge at points 1, 2 and 3. These points share line 4 and meet all seven lines.
* Include (4,2), (5,2), (6,6) and (7,6).

Write G₁ through G₈ for the remaining transitions, in order (4,1), (4,3), (5,5), (5,7), (6,1), (6,7), (7,3), (7,5). The table records the remaining edge indices in traversal order, with minus for reverse. Start at the first opposite flag in lexicographic order and traverse it from line to point, so the next edge shares its point. A simultaneous reversal of all signs merely exchanges the two transition conventions in the length-two equalities below.

| Bottom flag | Remaining edges |
|---|---|
| (2,1) | 7, −4 |
| (2,5) | 6, −2 |
| (3,3) | 5, −3 |
| (3,7) | 8, −1 |
| (4,2) | −8, 6 |
| (5,2) | −7, 5 |
| (6,6) | −3, 2 |
| (7,6) | −4, 1 |
| (4,1) | 8, −3, 4 |

The first eight rows identify the eight G's. The last forces the common transition to equal the identity. No commutativity of GL(E) is used. Hence there are global isomorphisms a_f onto the A spaces which sum to zero in every star.

## A determinant equal to two

Fix a point p. The four lines avoiding it are vertices of a complete graph on four vertices. Their six pairwise intersections are the other six points of the plane. The two other points of a line through p correspond to disjoint edges of the complete graph, hence to a perfect matching. The three such lines give the three matchings.

For b in B_(p,l), record b a_f on the 21 flags. Its support lies on the eight-cycle opposite (p,l), corresponding to the square obtained by deleting one matching in the complete graph. The recorded covectors alternate by sign around the eight-cycle and any one determines b, by perfectness. Equivalently, assign to an oriented edge of the complete graph the value at the first of its two incident flags. The value at the second is the negative of that at the first. This is an oriented square circulation with a single covector coefficient.

Number the four vertices 1,2,3,4. Orient the three squares as 13241, 12341 and 12431. Their coefficients along edges 23, 24, 34 are the rows of

    −1   1   0
     1   0   1
     0   1  −1

The determinant is 2. In any characteristic other than two these circulations are linearly independent, including with covectors as coefficients. The three B spaces at p thus form a direct sum of dimension 3m, contradicting the 2m star condition.

## Sharpness

In characteristic two take the vector space on 21 flag symbols modulo the sums of the three symbols at each vertex. Let A_f be the line of the symbol f and B_h the functional with value one exactly on flags opposite h. Each functional annihilates every star relation because it sees zero or two edges. Three incident functionals sum to zero by the same argument. Two distinct incident symbols are independent since the opposite patterns distinguish them, and likewise for the functionals. This meets all requirements with m=1. Taking direct sums gives any m.

## Application to a regular grade sector

Suppose a point and a line filtration are given for each Fano point and line on an ordinary finite-dimensional space. In each basis triangle p,q,r, suppose they split simultaneously on a direct sum decomposition, the three coordinates carrying weights (u,v,w). Assume the only triples with any weight on the outside levels +1 or −1 are the six permutations of (1,0,−1), each of multiplicity m. Other triples have all weights strictly between −1 and 1. Every triple has sum zero, and the filtration for the line pq has weight u+v, and cyclically. The decomposition may depend on the basis.

Let A_(p,l) be the intersection of the +1 subspaces at p and l. In the dual use the annihilators of all weights strictly above −1 at p and l and take their intersection B_(p,l). For l=pq these pick exactly weights (1,0,−1) and (−1,0,1) respectively in the splitting p,q,r. Two incident flags can be refined by one basis triangle, in which their two picked components span the full corresponding 2m outside grade. A nonopposite pair has zero evaluation because a top point grade at p has nonnegative weight for every line containing p, and conversely. For opposite (p,l),(r,n), take q at the intersection of l and n. In the basis p,q,r the two spaces pick the same summand and its dual. This proves both flag conditions and rules out such a sector in characteristic zero.

The obstruction does not apply to a general Gaussian filtration, which need not have outside grades. In particular it says nothing against an abstract existence argument in continuous dimension.
