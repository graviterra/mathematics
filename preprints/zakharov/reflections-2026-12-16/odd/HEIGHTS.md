# Exact height test for lifts of the odd four-cube

The projected sites are the 40 odd-sum points of the ternary four-cube. A mask prescribes zero, one or two distinct rational heights over each site. A site carrying two heights is called doubled. More than two points on any one fiber already fail the unit test by collinearity.

**Theorem.** A lift with specified rational heights is unit if and only if it passes the cycle test below on all eight signed links. A mask admits a rational unit lift if and only if the tests can be satisfied using **one common assignment of heights**. Different links can have different normalizations. No finite-field transfer is needed.

Here unit means that no subset of at least two labels has a strictly positive rational average equal to an integer affine combination of labels of the same subset. Both coefficient lists sum to one. Integer coefficients may be negative or zero.

## Cycles and the test

For each choice of a coordinate and a sign, restrict to the labels with that signed coordinate and delete the coordinate. The base of the resulting link consists of the origin and the twelve signed permutations of (1,1,0). For the four vectors Bᵢ = (x,y,xy) with x,y signs, the twelve sites are exactly (Bᵢ−Bⱼ)/2 for i ≠ j. A label there is a directed edge i → j. Each label over the origin is a separate loop, which can be placed at any one vertex. A doubled site gives two choices of edge, distinguished by height.

Consider every **simple directed cycle with a specific choice of label on each edge**, including each loop as a length-one cycle. For a cycle C write k(C) for its length, H(C) for its total height and μ(C) = H(C)/k(C) for its mean height.

* A link without cycles passes automatically. If the gcd of all cycle lengths is greater than one it also passes automatically.
* Otherwise there must be rational numbers a and d, with d positive, common to this link, for which every cycle satisfies

      H(C) − k(C) a ∈ {0, d, 2d, …, k(C)d}.

* At each of the two endpoints a and a+d separately, collect the cycles whose mean equals that endpoint. Such a collection must be empty, consist of just one loop label, or have lengths of gcd greater than one.

A lone loop with no other cycles meets the test by choosing its height as a and taking any positive d. With two loops and no other cycles take a to be the smaller height and d their difference. Acyclic edges impose no height restriction in that link.

## Why only the links matter

Suppose a forbidden comparison exists. The base projection of its common value is integral by the signed expression, has odd coordinate sum, and lies in the cube by the positive expression. It has either one or three nonzero entries. Every coordinate equal to a sign must be fixed at that sign on the whole support, since all positive coefficients are strict.

Three fixed signs leave just one possible base site. At two distinct heights a strictly interior point of the segment cannot be an integer affine combination of the two endpoints. Thus there is just one nonzero entry. The entire support lies in the corresponding link and both base expressions equal zero after deletion of the fixed coordinate.

For weights on the edges, a zero base sum in a link is precisely the circulation condition that incoming and outgoing weights coincide at every vertex. Indeed, twice the sum is the linear combination of the Bᵢ with coefficients given by outgoing minus incoming weight. The coefficients sum to zero, and the Bᵢ are affinely independent. This also handles loops and parallel edges.

A nonnegative integral circulation decomposes into simple directed cycles. Follow positive edges until a vertex repeats, subtract one copy of the resulting simple cycle and repeat. Clearing denominators gives the rational version. In particular every edge of a strictly positive circulation belongs to a cycle on its support.

**Signed circulations require care.** On the support of the forbidden comparison, let P be its positive circulation multiplied by a common denominator. If I is the integer circulation from the signed expression, both I+NP and NP are nonnegative integer circulations for some large positive integer N. Subtract their cycle decompositions. Thus I is an **integer** combination of simple directed cycles entirely on that support. Without a positive circulation covering the support this conclusion need not hold.

## Necessity

Work on a link with gcd one. Let Γ be the integer span of the pairs (k(C),H(C)). Its first coordinates span the integers. If the only cycle is one loop the test holds as above. In all other cases the cycle union has at least two labels.

If all means coincide, their common value at mass one belongs to Γ by Bézout. A positive average of all cycles gives the same point, a contradiction. For the same reason no height at mass one in Γ can lie strictly between the extreme means. Any rational height in this open interval is a rational weighted mean of all cycle means with strictly positive weights. First assign a sufficiently small common positive rational weight to each cycle, then distribute the remaining weight between the extremes. Dividing each cycle weight equally among its occurrences gives a strictly positive average on the cycle union. The signed combination in Γ uses that same union, allowing zero coefficients.

Choose (1,b) in Γ. The heights at mass zero form the group generated by the finitely many rationals H(C)−k(C)b. Since the means vary, this group has a positive generator d. The heights at mass one are precisely b+dℤ. No point of this progression lies strictly between the extreme means, so all means lie in some interval [a,a+d] between consecutive points. The differences H(C)−k(C)a are integer multiples of d, proving the displayed condition.

If an endpoint collection has gcd one, Bézout on its cycle lengths gives a signed combination of mass one at that endpoint. A positive average of these same cycles gives that height too. This violates the unit test unless the union consists of one label, necessarily one loop. This proves necessity of the endpoint condition.

## Sufficiency

Assume a forbidden comparison exists and use the link and support obtained above. The signed expression decomposes integrally on that support into cycles. Its mass is one, so cycles exist and their lengths have gcd one, also in the whole link. Normalize by subtracting a and dividing by d.

Every cycle total is now an integer between zero and its length. The signed expression therefore has integer normalized height. The positive expression, being an average of cycle means, has normalized height between zero and one. The common height must be one of the endpoints.

Every cycle on the support has that endpoint mean. Indeed any such cycle can be included with positive weight in the decomposition of the positive expression by subtracting one copy from its positive integral multiple P before decomposing the remainder. An average of numbers in [0,1] at an endpoint requires all contributors to equal the endpoint.

The endpoint collection consequently contains the cycles used by the signed expression. Their integer combination has mass one, so the endpoint gcd must be one. The positive circulation covers at least two labels, ruling out the single-loop exception. This contradiction proves sufficiency.

## A finite linear decision procedure for an unassigned mask

Use **global** variables Yᵥ for the upper height and Dᵥ for the gap at each occupied site v. Its heights are Yᵥ and Yᵥ−Dᵥ, with Dᵥ = 0 for singletons and Dᵥ > 0 for doubles. For each link requiring normalization use separate variables a,d. These gauges have no effect on the actual height shared by the three links of a triple.

In that link use the underlying simple cycles, with the label choice temporarily suppressed. There are at most twenty non-loop cycles, of lengths two to four, and one underlying loop. For each cycle C of length k define

    U(C) = sum over v in C of (Yᵥ−a),
    W(C) = sum over v in C of Dᵥ.

The test is equivalent to the following finite disjunction of linear constraints.

1. For each doubled site v on a cycle, choose Dᵥ = j d for an integer j from one through the length of a shortest cycle containing v. This follows by changing just that one label on a cycle. For a doubled loop the gap is d.
2. Choose U(C) = m d for an integer m between zero and k. Require W(C) ≤ U(C). Now every choice of labels gives a normalized integer total between zero and k. The smallest total is (U−W)/d and the largest is U/d.
3. A cycle can attain the lower endpoint exactly when U = W, and the upper endpoint exactly when U = k d. For each endpoint forbid simultaneous attainment by a triangle and any even cycle. If a loop occupies that endpoint, forbid every non-loop cycle there. These checks suffice because the non-loop lengths are 2, 3 and 4. In particular **two axis labels occupy both endpoints**. For q = 2 every non-loop cycle must satisfy both U > W and U < k d.

These conditions are finite disjunctions of linear equalities and inequalities over the rationals. After the integer alternatives are fixed no product of unknowns remains. For an unassigned mask one common positive rescaling makes all positive gaps and all positive d at least one. Rational linear elimination, including strict inequalities, decides each branch. For prescribed heights retain their actual values and use d > 0 directly. No choice of edge potentials is required.

A branch restricting all cyclic doubled edges to unit gap in their link normalization is a sufficient search for positive examples but its failure cannot exclude the mask. Conversely, omitting an endpoint exclusion can admit spurious examples. For instance, put heights zero and one over a signed axis and height zero on each side of one opposite edge pair in that link. The pair averages to the lower axis label. Checking only the upper endpoint would miss this immediate violation.

This is a written equivalence for lifts over the specified forty sites. It makes no claim that the enumeration of masks has been completed.
