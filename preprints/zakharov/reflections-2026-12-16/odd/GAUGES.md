# Matching the height choices across all eight links

An individual link can admit rational heights that contradict every assignment on the other links. The [integer checker](check_heights.py) retains the possible heights in one link up to translation, positive scaling and addition of a linear function of its projected coordinates. It then tests whether the same triple site could have the same height in all its links. The final contradiction is a linear equation with coefficients of one sign in strictly positive unknowns.

The input is a list of candidate 43-label masks, with doubles then singles as hexadecimal bit masks, using the numbering of [the doubled-site test](DOUBLED_SITES.md). Each mask has one or two heights at each occupied site. The enumeration of masks is a separate step. This checker proves an obstruction for every input row by exhausting necessary conditions. If even one branch remains undecided, it stops with an error.

## 1. Removing the continuous parameters in one link

Use the [height criterion](HEIGHTS.md). In a signed link, write q for its axis population. An edge on no directed cycle imposes no constraints in that link. Remove all such edges. When q = 0 and the remaining cycle lengths have gcd greater than one, discard the entire link. The empty edge set is harmless for any q. In all other cases the link can be normalized so every cycle sum is an integer between zero and its length, for every label choice.

If q = 2, the axis labels occupy both endpoints. If q = 1, temporarily reflect if necessary so the axis label occupies the lower endpoint. When q = 0 neither endpoint is reserved. For every retained doubled edge e the normalized gap g(e) is a positive integer. Changing the choice on that edge alone changes a cycle sum by the gap. Consequently

    1 ≤ g(e) ≤ shortest cycle length through e − q.

Enumerate these small integers independently. Use zero gap for a singleton. In a cycle C of length k let L be the sum of the lower heights and W the sum of the gaps. The bounds on L are

    1 if q ≥ 1, otherwise 0,    through    k − W − (1 if q = 2, otherwise 0).

L must be integral. Reject if a triangle and an even cycle can both attain the same endpoint. The endpoint tests use L = 0 for the lower endpoint, L+W = k for the upper one. These are the two extreme label choices. When q = 1 retain also the reflection of each list of lower heights h, given by −h−g. This uses the interval [−1,0] for the reflected list. Its change of origin is immaterial when matching the links.

It remains to enumerate h despite its entries being rational and initially unbounded. Add arbitrary vertex potential differences f(i)−f(j) on edges i → j. These telescope on every cycle. They also give exactly the freedom of a linear function on the three remaining spatial coordinates, because the four Bᵢ are affinely independent and the edge vector is (Bᵢ−Bⱼ)/2.

The routine `order` finds an undirected forest of retained edges whose lower heights can be set to zero by these potentials. It checks independence by joining the successive endpoint components. Starting from this forest, it records a sequence in which every next edge is the only unknown on some directed cycle. It requires every retained edge to be reached. Failure to find such a sequence would stop the calculation. No general assertion about the existence of such an ordering is required.

The tree equations are consistent by the forest property. At each recorded step, the next height is the chosen integer lower sum minus the known entries on that cycle. The routine `normalizations` branches over the full interval of permitted sums, testing each newly completed cycle. Every cycle is tested since no cycle lies entirely in the forest. Thus no rational solution is lost in the passage to finite lists of integer heights and gaps.

## 2. A comparison on a shared square

Let i name a link and x a retained triple in it. Write hᵢₓ and gᵢₓ for the selected integer lower height and gap. For any global solution there are common physical lower heights Hₓ, link scales sᵢ > 0 and affine functions Fᵢ with

    Hₓ + Fᵢ(x) = sᵢ hᵢₓ.

The physical gap at a doubled site must equal sᵢ gᵢₓ in every link retaining it. The function Fᵢ accounts for the link origin and the scaled vertex potential differences. Only the three coordinates other than the defining coordinate of the link are needed in its linear part.

Two links fixing different coordinates meet on at most four retained triples. If all four occur, their two free coordinates give the positions (±1,0) and (0,±1). The sum of the two heights on the first pair minus the sum on the second pair annihilates every affine function. Hence this difference, multiplied by the link scale, must be the same from both links. Use the smaller free coordinate index first in both calculations.

Append to this difference the local gaps of the common sites in increasing site order. Use zero for the difference when the square is incomplete. The two integer vectors must agree after multiplication by their respective positive scales. The routine `keys` therefore divides each vector by its positive gcd, leaving a zero vector unchanged. The primitive vectors must agree **with their signs**. This cheap test discards incompatible pairs before assembling the full system.

## 3. Simultaneous elimination

The recursive search picks a remaining link with the fewest options, tries every option, and restricts every other list by the pair tests. For each surviving complete choice, the routine `left` has eliminated the Hₓ and the coefficients of the Fᵢ from the displayed equations. It treats the right sides first as distinct formal symbols, so the elimination depends only on the retained incidence masks. Substituting sᵢ hᵢₓ into the resulting relations gives homogeneous integer equations in the eight scales. The checker also imposes equality of all retained copies of each physical gap.

All row operations use integer cross multiplication and division by a common positive divisor. A nonzero derived equation whose nonzero coefficients are all positive or all negative contradicts strict positivity of the scales. The routine `possible` checks for such equations during forward and backward elimination. This is a sufficient contradiction test. It need not decide every linear feasibility problem. An inconclusive result on any branch is reported as an unresolved mask, never counted as a rejection.

This calculation concerns precisely lifts over the specified odd four-cube sites. The equality of the global heights and the positivity of the local scales are both essential. The units of height may differ from link to link.
