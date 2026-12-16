# At most two private lattice points per support

**If a normalized five-dimensional unit configuration has 124 vertices, each maximal support has at most two distinct private lattice points.** A third such point would force a polynomial relation that cannot hold on that support.

[Lean statement](lean/TetraStereo/Combinatorics/ThreePrivate.lean#L28) · [Proof replay](REPLAY.md) · [Download the sources and evidence](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/three-2026-12-16/reproduction.zip)

The [proved interval](https://github.com/graviterra/mathematics/tree/97c2d93739ed0e2c7dc31017b34175dd1c74ee56/preprints/zakharov/two-2026-12-16) remains **42 ≤ L(5) ≤ 124**. This result constrains what equality at the upper end would require. It leaves open whether such a configuration exists.

## What counts as private?

Work in the normalized lattice of the vertices. A support is a nonempty set of vertices whose strictly positive weighted average can be an integral point, with weights summing to one. Maximal means maximal by inclusion among such sets. A point is private to F if it has a representation using at least two vertices and exactly one maximal support contains all vertices of that representation, namely F. The representation may use just a small part of F. We count different points, regardless of how many representations each has.

The [formal hypotheses](lean/TetraStereo/Combinatorics/ThreePrivate.lean#L19) include the normalized hull condition, the unit condition and at least 124 labels. The theorem also [bounds the points represented using all of F](lean/TetraStereo/Combinatorics/ThreePrivate.lean#L36) when F has at least two labels.

## Why three points are impossible

1. **Count polynomial tests.** In five variables there are 126 monomials of total degree at most four. At 124 vertices, three extra points make 127 evaluations. At a suitable prime the original vertices are independent under these tests, so [a relation must use an extra point](lean/TetraStereo/Combinatorics/ThreeDepend.lean#L33).
2. **Find where the relation can live.** For private points on F, every original coefficient outside F is zero. The [localization theorem](lean/TetraStereo/Combinatorics/ThreeResult.lean#L21) allows any finite number of added points whose possible maximal supports are covered by three chosen supports. It works from 113 vertices for primes above three when the original reduction is hollow. Repeating F three times gives the case we need.
3. **Drop a coordinate.** All three added points and F lie on a common integral hyperplane. [One choice of prime and projection](lean/TetraStereo/Combinatorics/ThreeReduction.lean#L35) preserves hollowness on the original labels of F and keeps the three new points distinct from them and each other. We can now work in four dimensions.
4. **Recover all weights.** The remaining original labels with nonzero weight lie in the affine span of the three new points. At most four original labels can lie in this plane and at most two on any line. That leaves at most seven points in total and at most five on any line. [Quartic interpolation](lean/TetraStereo/Combinatorics/QuarticTriple.lean#L42) makes every coefficient zero, contradicting step 1.

The [general interpolation theorem](lean/TetraStereo/Combinatorics/QuarticPoint.lean#L52) works in arbitrary dimension over a prime field. With at most 2*k* + 1 distinct points and at most *k* + 1 on a line, polynomial tests through degree *k* determine all weights. To isolate a target, group the remaining points by their directions from it. Pair points from different groups, leaving singletons as needed. A product of at most *k* affine forms separates the target from all the other points.

The three-support argument builds on the marked-point method of [Wu and Peng](https://doi.org/10.5281/zenodo.25068162). The next question is how the constraints interact when points are shared between supports. No claim of priority is made. External mathematical review is pending.

Graviterra · Research with ChatGPT Astra · 16 December 2026
