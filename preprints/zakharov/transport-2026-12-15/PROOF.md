# Why the two reading tests recover the maxima

[Results](README.md) · [42-point geometry](GEOMETRY.md) · [Replay](REPLAY.md)

Fix *p* prime, a field *K* containing the prime field and points *x*₁, …, *x*ₘ in *K*⁵. An affine reading sends a vector *y* in *K*⁵ to *c* + ∑ⱼ *u*ⱼ*y*ⱼ, with coefficients in *K*. A mixed list has length *p* and uses at least two labels. The two conditions in [the table](README.md#the-test) allow the reading to depend on the list.

## 1. Global readings recover the weak maximum

For a prime-field configuration with no mixed zero sum, each mixed list has a nonzero sum in at least one coordinate. That coordinate provides a global reading, even after embedding the configuration into an extension field.

Conversely, collect the global prime-valued readings as rows and subtract the value at one fixed label from every entry of each row. Subtracting a constant leaves every length-*p* sum unchanged. The resulting matrix factors through the five coordinates over *K*, so its rank is at most five. Its entries belong to the prime field. A nonzero minor stays nonzero in the extension, so the rank bound holds over the prime field as well. Take a basis of rows and pad with zeros. The columns now form a five-dimensional prime-field configuration. A mixed zero sum on these columns would annihilate every reading, which contradicts the global condition.

[Rank and construction](lean/TetraStereo/Combinatorics/ShortTransportGlobal.lean) · [Both implications](lean/TetraStereo/Combinatorics/ShortTransportDecision.lean#L20)

## 2. Local readings recover the bounded affine tests

For 2 ≤ *m* ≤ 127 take *p* > 2<sup>1048576</sup> and use the row bounds for 126 labels when *m* ≤ 126, or 127 otherwise. A test tree assigns a short matrix of integer rows to a set of labels. At each node the rows must be affine on those labels. The matrix excludes a certain positive average involving all the labels. A smaller support may still admit an average, so the tree checks its maximal surviving supports recursively. The same point coordinates have to work at every node.

**From a tree to readings.** If any row has nonzero sum on the list, its affine expression works. If all sums vanish, the modular multiplicities give integral averages on the rationally saturated row span. The support must then lie in a child. Continue in that child. The support keeps the original mixed list, so the recursion must supply a reading. [Descent on the list](lean/TetraStereo/Combinatorics/ShortTransportReadout.lean)

**From readings to a tree.** Fix a nontrivial subset of labels. Collect all affine functions taking prime-field values on this subset, identifying functions with the same values there. These finite rows give a prime-field vector at each label. No mixed zero sum can use every label in this subset. Otherwise a local reading detecting the list would itself be one of the collected rows. Smaller subsets get to choose fresh rows.

The [separation argument](lean/TetraStereo/Combinatorics/ShortTransportFull.lean#L165) needs only this full-support exclusion. Its approximation step would produce strictly positive multiplicities, hence a surjection onto the support. A separating row for the collected vectors pulls back to an affine expression on the original points. Repeat until a terminal matrix is reached. Independence of bounded rows survives reduction, and the dimension of the affine function space drops on each child.

[Collecting the readings](lean/TetraStereo/Combinatorics/ShortTransportQuotient.lean#L29) · [Rank descent](lean/TetraStereo/Combinatorics/ShortTransportAssemble.lean) · [Equivalence and cost](lean/TetraStereo/Combinatorics/ShortTransportEquivalence.lean#L47)

The resulting **statement** of the finite test only quantifies over points, finite lists, coefficients and values. The proof uses real estimates and the earlier tree theory internally.

## 3. Keeping one choice of coordinates across characteristics

For up to 126 labels the integer entries in the trees have absolute value at most 2<sup>2685</sup>. Whether one such row is affine is a comparison of ranks before and after adjoining the row. The matrices have at most seven columns, including the constant and the test row. All required minors are zero tests involving at most 7! summands, with at most seven factors per product. Depth 6000 suffices for these computations. [Determinant argument](lean/TetraStereo/Combinatorics/ShortTransportMatrix.lean)

A [chain](lean/TetraStereo/Combinatorics/ShortTransportPair.lean) relates elements of two fields at each arithmetic depth. Soundness means the related elements vanish together. To adjoin one coordinate while preserving depth *t*, expand expressions in that coordinate as polynomials of degree at most *D* = 2<sup>*t*</sup>. Their paired coefficients use depth at most 3*D* in the preceding chain.

- If no nonzero polynomial in the source tests vanishes there, avoid the finitely many target roots. The source field is finite and the target algebraic closure is infinite.
- Otherwise, choose a corresponding target root preserving every required nonvanishing test. If all roots were forbidden, one violating factor per root occurrence would give a product divisible by the target polynomial. Counting multiplicity handles repeated roots. Paired pseudo-division would force the source product to vanish, a contradiction.
- If the chosen root misses a required equality, paired pseudo-division gives a lower-degree equation still vanishing at the source coordinate. Repeat in strictly decreasing degree.

[Guard product](lean/TetraStereo/Combinatorics/ShortTransportGuard.lean) · [Pseudo-division](lean/TetraStereo/Combinatorics/ShortTransportRemainder.lean) · [Selection](lean/TetraStereo/Combinatorics/ShortTransportSelect.lean) · [Adjoining a pair](lean/TetraStereo/Combinatorics/ShortTransportAdjoin.lean)

One step costs 5*D*² + 7*D* + 3 in the preceding chain. Iterate once per free entry. Common integer representatives at the initial depth grow by squaring. This gives [the displayed threshold](README.md#the-numbers). The entire array moves together, including entries shared by several supports.

A normalized prime-field witness with at most *r* free entries at *p* > T(*r*) yields a realization of the same tree in algebraic numbers. The procedure moves a finite pattern of simultaneous affine tests and may change every coordinate. Specializing all its data together at arbitrarily large primes and using [qualitative stabilization](https://github.com/graviterra/mathematics/tree/main/preprints/zakharov/2026-12-15/) proves the lattice upper bound. In the other direction, a size attained on the lattice is attained over some sufficiently large auxiliary prime field. Transfer to the algebraic closure in the prescribed characteristic. The argument uses the existence of large suitable auxiliary primes without needing an effective cutoff for equality.

[Changing characteristics](lean/TetraStereo/Combinatorics/ShortTransportSwitch.lean) · [Normalized transfer](lean/TetraStereo/Combinatorics/ShortTransportNormal.lean) · [Prime divisors of nonzero obstructions](lean/TetraStereo/Combinatorics/ShortTransportClosed.lean)

## 4. Why a specified finite extension suffices

Start in the same positive characteristic. Track an iterate of Frobenius fixing all target coefficients. It permutes the distinct roots of each nonzero polynomial with those coefficients. For degree at most *D*, raising this permutation to the power *D*! fixes every root. If the chosen value is outside all these root sets, choose a point in the quadratic extension of the enlarged fixed field, outside that enlarged field. For previous period *a*, the enlarged field has size *p*<sup>*a* · *D*!</sup>. All the same nonvanishing tests survive.

One can therefore multiply the period by 2*D*! at each step, with the uniform choice *D* = 2<sup>*t*(*r*)</sup>. Starting from period one gives the degree *e*(*r*) in the [field formula](README.md#the-numbers). To recover coefficients of an affine reading defined over a larger field, apply a linear retraction fixing the smaller field. This works simultaneously on all given values.

[Root permutation](lean/TetraStereo/Combinatorics/ShortTransportOrbit.lean) · [Quadratic escape](lean/TetraStereo/Combinatorics/ShortTransportEscape.lean) · [Iterated period](lean/TetraStereo/Combinatorics/ShortTransportPeriod.lean) · [Finite field](lean/TetraStereo/Combinatorics/ShortTransportField.lean) · [Retraction](lean/TetraStereo/Combinatorics/ShortTransportFinite.lean)

## 5. Why 127 points are impossible

Here *K* is a finite extension of the prime field and *p* > T(630). Translating a chosen point to the origin leaves 126 × 5 = 630 entries. The certificates at 127 labels require slightly larger integer constants. After the first adjoining step, integer constants from depth one of the original chain are available at depth zero, allowing absolute values up to 2<sup>5370</sup>. This covers the extra label. A local realization on 127 labels would lift to algebraic numbers and specialize to a prime-field configuration of size 127, contradicting the existing 126-point moment bound. Restricting any larger configuration to 127 labels gives the same contradiction.

[Translation](lean/TetraStereo/Combinatorics/ShortTransportAnchor.lean#L35) · [Specialization](lean/TetraStereo/Combinatorics/ShortTransportLimit.lean) · [Uncapped theorem](lean/TetraStereo/Combinatorics/ShortTransportResult.lean#L16)

## 6. Why only 89 entries at 43 labels

For 43 ≤ *m* ≤ 126 and a prime-field witness at *p* > 2<sup>1048576</sup>, there are three ways to economize on the five coordinates.

1. If *m* ≤ 2*L*(4), use two copies of a compressed four-dimensional maximizer. One binary coordinate separates the copies and only one entry per label is unrestricted. This [product argument](lean/TetraStereo/Combinatorics/ShortTransportDouble.lean) removes the need to know *L*(4) in advance.
2. Above the product bound, three independent bounded directions modulo constants leave at most two free entries per point.
3. In the remaining rank-two case the projection lies in a doubled triangle. Each midpoint carries at most nine labels. Counting corners twice and midpoints once gives at least 2*m* − 27 incidences on its three sides. One side thus carries *s* ≥ ⌈(2*m* − 27)/3⌉ labels. At 43 labels this means at least 20. The four-dimensional section supplies two more bounded directions on that side. Their affine expressions extend to all the points. The cost is one free coordinate everywhere and two further coordinates only off the side.

[Large side](lean/TetraStereo/Combinatorics/ShortTransportChartTriangle.lean#L96) · [Four-dimensional section](lean/TetraStereo/Combinatorics/ShortTransportChartFace.lean) · [Extra directions](lean/TetraStereo/Combinatorics/ShortTransportChartExchange.lean) · [Counting free values](lean/TetraStereo/Combinatorics/ShortTransportChartCoding.lean)

For 43 points this gives 43 + 2(43 − 20) = **89**. For every size up to 53, **106** suffices in all three cases. The [budget theorem](lean/TetraStereo/Combinatorics/ShortTransportFinal.lean#L19) combines the inequalities. The [comparison theorem](lean/TetraStereo/Combinatorics/ShortTransportDecision.lean#L51) uses identical coordinate budgets for both problems.

The earlier [five-size comparison](https://github.com/graviterra/mathematics/tree/main/preprints/zakharov/moduli-2026-12-15/) confines disagreements to sizes 43–53. Beyond T(106) upward exceptions are excluded, so testing just the next size suffices. To obtain a two-sided numerical cutoff in Lean, it would suffice to exclude the remaining shortfalls or prove that the 43-point test fails.
