# Six independent heights in every summand

A four-dimensional configuration of twenty points has a stronger property than maximality. Take **p−1 different copies**, varying the six heights independently in every copy. One choice from each copy can give every point of the four-dimensional field. This also rules out arbitrary extensions of forty points on twenty parallel chords in dimension five under the projection hypothesis below.

## The mixed sum theorem

Let p be an odd prime. In each slot j from 1 to p−1 take the following set in the four-dimensional vector space over the field with p elements.

* Take all eight sign triples with fourth coordinate zero.
* At each of the six signed unit vectors s eᵢ in three-space take both fourth coordinates ±h(j,i,s), where h(j,i,s) is nonzero. Neither equal heights nor relations between heights in different slots are required.

**The sum of these p−1 sets is the entire space.** Translations of individual sets are harmless, since their sum just translates the target. A common invertible linear change of coordinates is also harmless.

Fix the desired first three coordinates. Fourth coordinate zero can always be reached by using just the sign triples. Each coordinate can independently have any even integer sum from −(p−1) to p−1, giving all residues.

Choose integer representatives z₁,z₂,z₃ with even sum that minimize the sum of squares. Such representatives exist since adding p to one coordinate changes the parity. Reflect individual axes for convenience, carrying along their heights, so the three representatives are nonnegative. For any two coordinates,

    zᵢ + zⱼ ≤ p.

Otherwise subtracting p from both would preserve the parity and strictly reduce the sum of squares. Put S = z₁ + z₂ + z₃.

When S ≤ p−1, use zᵢ centers at +eᵢ and fill every remaining pair of slots with opposite centers, choosing their fourth-coordinate signs freely. The Cauchy–Davenport theorem gives at least min(p,1+(p−1)) possible heights. Here and below its iterated form says the size of a sum of nonempty sets is at least the minimum of p and one plus the sum of their sizes minus one per set.

Otherwise put

    t = (S−p+1)/2,     nᵢ = zᵢ−t.

Now t is a positive integer. By the pair inequalities zᵢ ≥ S−p = 2t−1, so nᵢ ≥ t−1. Use t slots at the all-positive corner and nᵢ slots at +eᵢ. This uses t + S−3t = p−1 slots and gives the required spatial target.

**Three centers can trade places with three corners.** Group t−1 disjoint triples of center slots, taking one from each axis. A triple has spatial total (1,1,1). Its three independent height signs give at least four fourth-coordinate sums by Cauchy–Davenport. When p = 3 no triples are needed, since S ≤ 3p/2. In the very same three slots one can alternatively take

    (−1,1,1,0),   (1,−1,1,0),   (1,1,−1,0).

These preserve the spatial total and give height zero. Thus the height set of the block is symmetric under negation, contains zero and has size at least four. Its size must be odd, so it is at least five.

There are p−1−t−3(t−1) individual center slots left. Applying Cauchy–Davenport to the blocks and those slots gives at least

    1 + 4(t−1) + p−1−t−3(t−1) = p−1

possible heights. Their set is symmetric. If anything is missing it can only be zero, which was already supplied by the all-corner construction. This proves the theorem.

For example take p = 11 and spatial target (4,5,5). These representatives satisfy the pair inequalities and minimize squared norm among even-sum representatives. Here S = 14, t = 2 and the center counts are (2,3,3). Two corners, five individual centers and a single three-slot block supply at least ten heights. The eleven residues are covered after including the all-corner choice.

## Consequences over the rationals

The standard large-prime criterion for rational unit configurations rules out a nonconstant zero sum of length p for every sufficiently large prime. For clarity, the direction used here follows by clearing denominators and adjoining a final coordinate one. If such sums exist for unbounded primes, pass to an infinite subsequence with the same support of at least two labels and the same mean. The mean lies in a bounded set of integer vectors and is in the strictly positive rational convex hull of that support. Its augmented vector belongs to the rational span of the augmented labels, and p times this vector lies in their integer span. Two different primes give an integer Bézout combination, so the mean itself is an integer affine combination on the same support. This contradicts the unit condition.

Apply the theorem with every slot equal to a fixed rational twenty-point configuration of this form, after reduction at sufficiently large primes. An additional point would be cancelled by p−1 choices of old points. Therefore no such point can be adjoined. This complements the unit property of the cube construction.

In dimension five, suppose **twenty distinct parallel lines each carry two points** and the projection along those lines is rationally affinely equivalent to one of these twenty-point configurations. At a sufficiently large prime, an extra point could again be cancelled in projection with p−1 choices, allowing repetitions. In the remaining coordinate each slot offers the two distinct endpoints of its selected chord. Cauchy–Davenport covers the field in that coordinate. This gives a nonconstant zero sum and rules out any extra point. The chords need no common length, midpoint relation or alignment of their endpoint heights. Taking the product of a unit twenty-point set and a binary coordinate attains forty.

This is a written proof for the specified projection. It does not classify all twenty-point configurations in four dimensions or give an unrestricted upper bound of forty in five dimensions.

[Exact small-prime checks](check_mixed.py) · [Replay output](check_mixed.log)
