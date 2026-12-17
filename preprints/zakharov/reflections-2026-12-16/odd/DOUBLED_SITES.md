# A finite obstruction for rational lifts of the odd four-cube

Project a rational unit configuration in five dimensions by a rational affine map of rank four into the odd-sum sites of the ternary four-cube. There are 40 sites, comprising 8 signed coordinate vectors (axes) and 32 points with exactly three nonzero entries (triples). All projected fibers are lines, so each holds at most two labels. Three collinear rational labels would put a label in the interior of a segment, immediately violating the unit test.

**Result.** At least 13 doubled sites force at most **42 labels**. At least 17 force at most **40**. The heights in the fibers are arbitrary rational numbers. This is a written reduction with a finite exact calculation. The projection hypothesis remains essential.

## The graph at a signed axis

Fix one coordinate to one of its two signs. Delete that coordinate. The remaining sites are the origin and the twelve permutations and sign choices of (1,1,0). Write B for the four triples (x,y,xy) with x and y signs. The twelve sites are precisely (Bᵢ−Bⱼ)/2 with i ≠ j. Think of these as directed edges i → j, and of an axis point as a loop. We call this the link. Every triple occurs in three links.

All directed cycles average to the given axis by telescoping. It suffices for the following obstructions to use the six simple cycles of length two, eight of length three and six of length four, together with the loops.

## Doubles first

Write D for the set of doubled sites. The projected points in D cannot have a nonconstant p-term zero sum for arbitrarily large primes. Indeed, for each slot there would be two possible heights differing modulo p, once we exclude finitely many primes. By Cauchy–Davenport even p−1 such slots suffice to prescribe the height. This violates the [large-prime test](MIXED_TWENTY.md#consequences-over-the-rationals). The same argument allows a single slot belonging to a singleton.

Within D a link cannot have cycles of relatively prime lengths k and j, as long as at least one is a non-loop. Every large prime can be written as a positive combination of the two lengths. Repeating those cycles gives the forbidden sum. Therefore a doubled axis allows no directed cycle on the doubled edges. Without a doubled axis, a triangle cannot coexist with an even cycle.

There is a further restriction on each proposed singleton site outside D. If that singleton completes a cycle of length j with edges of D and the link in D has a cycle of length k coprime to j, exclude the singleton. For a singleton axis take j = 1. Choose arbitrarily large primes p congruent to j modulo k. Use the newly completed cycle once and the old one (p−j)/k times. Exactly one of the p slots lacks two height choices. This uses only the coprime residue classes modulo 1, 2, 3 or 4, for which the infinitude of primes follows for example from Dirichlet's theorem.

The first pass enumerates D and keeps every outside site still individually possible by these tests. Some surviving sites can be mutually incompatible.

| Doubles | Most remaining possible singletons | First upper bound |
|---:|---:|---:|
| 20 | 0 | 40 |
| 19 | 2 | 40 |
| 18 | 4 | 40 |
| 17 | 6 | 40 |
| 16 | 10 | 42 |
| 15 | 12 | 42 |
| 14 | 16 | 44 |
| 13 | 21 | 47 |

No larger D survives. We give a second test below for the rows exceeding 42.

## Endpoint constraints on an entire link

Let q be the number of axis labels in this link, from zero to two. Each active edge has one or two heights. For each non-loop simple cycle C let d(C) be the number of its doubled edges. A necessary condition is that some subset U of the twelve edges has all the following properties.

1. The cycles in U cannot include both a triangle and an even cycle. If q = 2 there can be no cycle in U.
2. Every active cycle C satisfies |U ∩ C| ≥ d(C), strictly if q ≥ 1.
3. The cycles attaining equality in the preceding inequality cannot include both a triangle and an even cycle.

Only inclusion-maximal U satisfying condition 1 need be tried. Enlarging U preserves condition 2 and can only remove equalities in condition 3.

**Proof.** If there are no active cycles the conditions are immediate. If q = 0 and all active cycles have compatible lengths as in condition 1, take U equal to the active edges. Otherwise the lengths of active cycles including loops have gcd one.

Record (length, total height) for every cycle with every choice of its labels. Include the individual loops. The integral span of these vectors has an element of first coordinate one. None of its heights at first coordinate one can lie strictly between the smallest and largest cycle means. Indeed a rational number strictly between them can be written as an average of all the cycle means with strictly positive rational weights. Divide each weight equally among the labels of that cycle. This gives a positive average at the same axis and height as an integer affine combination, using the same union of labels, which is forbidden. If all means coincide that common value gives the same contradiction, as a non-loop cycle is present.

Consequently the heights at length one form a translate of a nonzero cyclic subgroup of the rationals, since the group is finitely generated and the means vary. All cycle means lie in one closed interval between consecutive such heights. Translate and rescale the height coordinate so that interval is [0,1]. Every cycle sum is now an integer between zero and its length. An axis label has height zero or one. Reflect to put a sole axis label at zero. With two axis labels both endpoints are occupied.

A non-loop cycle cannot have mean at an occupied endpoint, since the axis label would be its average. Nor can two cycles of coprime lengths have mean at the same endpoint, by taking a positive average on their union and applying Bézout to the two lengths. A doubled edge on a cycle has height gap at least one, by comparing the two integer sums using its two choices.

For each active edge e take its upper height h(e) and assign cost 1−h(e). Every directed cycle has nonnegative integer total cost. Within each strongly connected component choose a root and write f(v) for the shortest cost from this root to v. The adjusted costs

    1−h(e) + f(u)−f(v),     e = u → v,

are nonnegative. They are integers as well. Append any directed return path from v to the root both to a shortest path to v and to a shortest path to u followed by e. The difference of the resulting two closed-walk costs is the adjusted cost, and every closed walk decomposes into simple cycles. Edges between components are on no cycle and can be ignored.

Take U to be the edges within components with adjusted cost zero. On each cycle the potentials cancel. An all-U cycle has upper mean one, proving condition 1. Every other edge on a cycle has adjusted cost at least one, so the upper cycle sum is at most |U ∩ C|. The lower cycle sum is at most |U ∩ C|−d(C), yet must be nonnegative, strictly positive if q ≥ 1. Every equality therefore forces lower mean zero. The endpoint restrictions give conditions 2 and 3.

## Exhaustion

The [enumerator](check_doubles.py) uses only standard-library Python integers and [local cycle masks](cycle_bounds.py). There is no search over rational heights. Signed coordinate permutations let us sort the four counts of doubled axes per coordinate, placing any lone doubled axis at the negative sign. All 15 weakly increasing profiles over {0,1,2} occur in the search.

For each profile the increasing recursion tries the 32 triple bits. It removes a future double only if adding it would violate the doubled cycle rule in one link. This exclusion persists when other doubles are added. The same monotonicity applies to the single-site exclusions. The three affected links are updated whenever a triple is added. The recursion stops a branch when even taking all remaining candidates cannot reach the minimum doubled count.

For each surviving D with 2|D| plus the remaining singleton count at least 43, keep exactly 43−2|D| of those singletons in every possible way. Deleting excess singleton labels preserves the unit property. The second test rejects every such choice in at least one link. This completes the claimed bound.

The [log](check_doubles.log) gives histograms indexed from zero by the number of first-pass singleton survivors. Example hexadecimal masks use bits 0 through 31 for triples ordered lexicographically with −1 < 0 < 1, then bits 32 through 39 for axes by increasing coordinate and negative sign first. These are witnesses to first-pass counts only. Counts are after the stated axis normalization and do not count affine equivalence classes.

## What happens at twelve doubles?

There are masks with twelve doubles where these two tests by themselves do not rule out 43 labels. For instance, in the bit numbering above take doubles `f5900f0000` and singles `026ff009f6`. They are disjoint and pass both tests. This is a witness to a limitation of the tests. It supplies no rational heights.
