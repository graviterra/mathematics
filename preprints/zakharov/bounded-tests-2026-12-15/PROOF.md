# From a forbidden sum to a finite catalogue

[Results](README.md) · [Replay](REPLAY.md)

## 1. Why the support matters

A support is the set of labels used by a list. The integer formulation in [ZakharovLower](lean/TetraStereo/ZakharovLower.lean) rules out an equality between the average of a mixed list and a signed integer combination of those same labels with coefficients summing to one. This is the intrinsic convention. The [geometric correspondence](https://github.com/graviterra/mathematics/blob/6c64d0fce0300a42effd6cc60604ab2708399fa7/preprints/zakharov/2026-12-15/lean/TetraStereo/Combinatorics/FaceVertices.lean#L50) identifies the attainable sizes with the polytope formulation.

An integer row gives one value for each label. We ask that its values agree with a single affine function on the points in the chosen support. Over a prime field the values are reduced modulo the prime. Different rows may use different affine functions.

Take a matrix of such rows, beginning with the constant one. Its **saturation** consists of all integer rows in their rational span. For example, saturation adds (0,1) to the span over the integers of (1,1) and (0,2). A matrix is [terminal](lean/TetraStereo/Combinatorics/ShortRows.lean) if no strictly positive weights of total mass one give integer averages on the whole saturation. Terminality excludes a witness using every label. It need not exclude one using only a few labels.

## 2. Constructing a short test

Write *n* for the label cap. Start with the constant row. After *t* nonconstant rows, let *E* bound the absolute values of the maximal minors. Initially *E* = 1. The next row and updated determinant bound obey

```text
B = 2n [1 + (2n+1)(2nE)²]
E′ = (t+2) E B
```

[ShortRows](lean/TetraStereo/Combinatorics/ShortRows.lean) calls these quantities `cap n t`, `cost n (t+1)` and `cost n t` for *B*, *E′* and *E*, respectively.

**Control the weights.** Suppose the current matrix is nonterminal. Fix all its averages. For each label, shrink the support of a nonnegative witness while keeping that label positive, until its occupied columns are independent. Complete those columns to a basis. Cramer’s rule gives a positive coordinate of at least 1/*E* at the chosen label. Averaging the witnesses over the *s* labels gives a single weight vector with every coordinate at least 1/(*sE*). All rationally generated tests retain their old averages. [ShortWeights](lean/TetraStereo/Combinatorics/ShortWeights.lean) · [ShortSource](lean/TetraStereo/Combinatorics/ShortSource.lean)

**Separate the weights.** A modular relation has residues between zero and *p* − 1. Divide them by *p* and read them on the unit circle. If these points are all too close to the phases of the positive weights, each residue is positive and their sum is a positive multiple of *p* strictly below 2*p*. That gives a forbidden mixed sum. [ShortChord](lean/TetraStereo/Combinatorics/ShortChord.lean) supplies an explicit exclusion radius δ = 1/(*sE*).

The [finite character average](lean/TetraStereo/Combinatorics/PhaseMean.lean) then detects a short integer frequency that kills every modular relation and has nonintegral average on the chosen weights. The [quantitative peak estimate](lean/TetraStereo/Combinatorics/ShortPhase.lean) uses 2*s* copies of the short factor and length 1 + (2*s* + 1)(2/δ)². Since *s* ≤ *n*, the frequency fits the bound *B*. [Affine duality](lean/TetraStereo/Combinatorics/PhaseSpan.lean) makes it a realizable row. For an integer source, take arbitrarily large good primes and use the finite box to keep a recurring row. [ShortRational](lean/TetraStereo/Combinatorics/ShortRational.lean) brings it back to the rational affine span.

**Stop by rank.** The new row lies outside the old rational span because its average is nonintegral. [ShortMinors](lean/TetraStereo/Combinatorics/ShortMinors.lean) controls every maximal minor. An independent matrix remains independent modulo a prime exceeding that bound. In dimension *d*, affine evaluation has dimension at most *d* + 1, including constants. Attempting to append the next row would produce *d* + 2 independent rows. The source bound thus uses `cost n (d+1)`. [ShortExtend](lean/TetraStereo/Combinatorics/ShortExtend.lean) · [ShortSource](lean/TetraStereo/Combinatorics/ShortSource.lean)

## 3. Handling every smaller support

Allow zero weights. Retain only inclusion-maximal supports of integral averages on the saturation, with at least two labels. Every mixed list still needing a test fits inside one of these children. Two distinct children cannot have a midpoint with all averages integral, since the support of that midpoint is their union. [ShortSupport](lean/TetraStereo/Combinatorics/ShortSupport.lean)

Choose one weight vector per child and one separating integer test per pair. Record the integer averages, then subtract one fixed child’s record. Their differences factor through the *t* nonconstant rows, so the resulting matrix has real rank at most *t*. Its rank modulo two is at most that large, and its rows are distinct modulo two by midpoint separation. This gives at most 2<sup><i>t</i></sup> children, even when they overlap. [ShortParity](lean/TetraStereo/Combinatorics/ShortParity.lean)

On a child, the columns cannot span the entire current row dimension. Otherwise small positive weights on the missing labels could be compensated on a basis inside the child. That would contradict terminality. [ShortDrop](lean/TetraStereo/Combinatorics/ShortDrop.lean) proves the resulting dependence in every characteristic. Independence on the full source and affine realization turn this into a strict drop in source dimension. [ShortDimension](lean/TetraStereo/Combinatorics/ShortDimension.lean)

This builds a tree of height at most *d*. For a rational target, or a prime target above `cost n d`, a violation gives normalized multiplicities with integral averages on the saturated rows. It therefore descends through a child at every step, which a finite tree forbids. [ShortMass](lean/TetraStereo/Combinatorics/ShortMass.lean) · [ShortTree](lean/TetraStereo/Combinatorics/ShortTree.lean) · [ShortBuild](lean/TetraStereo/Combinatorics/ShortBuild.lean)

## 4. Eliminating the affine coefficients

For each tree, record just the nonconstant rows and the labels where they apply. One alternative specifies affine evaluations on a **single configuration**. With explicit affine coefficients these are simultaneous bilinear equations. The classical finiteness proof uses the bounded integer entries and a finite product over the children at each node. [ShortFinite](lean/TetraStereo/Combinatorics/ShortFinite.lean)

In dimension five with at most 126 labels the [verified bounds](lean/TetraStereo/Combinatorics/ShortCatalogue.lean#L119) per alternative are

| Quantity | Upper bound |
|---|---:|
| Nodes | 21,025 |
| Nonconstant rows | 26,245 |
| Point coordinates and affine coefficients together | 158,100 |
| Bilinear equations | 3,306,870 |
| Absolute value of a prescribed integer | strictly below 2<sup>2685</sup> |

The determinant version needs only the point coordinates. On one row’s support form the matrix of points with a constant column. A proposed row is realizable if adjoining it as one more column leaves the rank unchanged. For some *j* ≤ 6 there must be a nonzero original minor of order *j*, and every enlarged minor of order *j* + 1 must vanish. This works even for deficient rank. [ShortDet](lean/TetraStereo/Combinatorics/ShortDet.lean) · [ShortBoundary](lean/TetraStereo/Combinatorics/ShortBoundary.lean)

Rational realizations can be scaled by one common denominator to give integral coordinates. [ShortScaling](lean/TetraStereo/Combinatorics/ShortScaling.lean) proves preservation at every node. The [size sets](lean/TetraStereo/Combinatorics/ShortSizes.lean) are initial intervals, giving the 43-label test and the comparison at adjacent sizes.

## 5. A separate bound for fixed coordinates

A failed reduction must lose an integral affine test on the exact support of the offending list. If every such row reduced successfully, all their list averages would be integral, contradicting the terminal matrix on that support. Apply the minor bound directly to an independent subset of the original homogeneous coordinate rows. The constant row costs one. With separate positive bounds *b*<sub>1</sub>, …, *b*<sub><i>d</i></sub>, the product of the bounds times (*d* + 1)! suffices. No short-row radius enters this estimate. [ShortReduction](lean/TetraStereo/Combinatorics/ShortReduction.lean) · [ShortHeight](lean/TetraStereo/Combinatorics/ShortHeight.lean)

For the lost row, select independent augmented point rows whose independence fails when the test column is removed modulo *p*. They lift to independent augmented rows over the rationals, where the affine test cannot increase rank. Thus the original homogeneous rows on these labels were independent over the rationals. There are at most *d* + 1. Extend them to a rational basis. Every maximal minor on that basis vanishes modulo *p* and at least one is a nonzero integer. [ShortLoss](lean/TetraStereo/Combinatorics/ShortLoss.lean) · [ShortBasis](lean/TetraStereo/Combinatorics/ShortBasis.lean) · [ShortExceptional](lean/TetraStereo/Combinatorics/ShortExceptional.lean)

## Separate lemmas

- [EdelOdd](lean/TetraStereo/Combinatorics/EdelOdd.lean) gives the 42-point lower bound at every odd prime. [Hill45](lean/TetraStereo/Combinatorics/Hill45.lean) checks the [classical 45-cap](https://www.sciencedirect.com/science/article/pii/S0097316502932619) at prime three. If *L*(5) is less than 45, stabilization cannot start at three.
- [CarrierBudget](lean/TetraStereo/Combinatorics/CarrierBudget.lean) and [CarrierWeights](lean/TetraStereo/Combinatorics/CarrierWeights.lean) prove counting inequalities with explicit local premises. They do not establish those geometric premises for every configuration.
- [ThresholdNumbers](lean/TetraStereo/Combinatorics/ThresholdNumbers.lean) and [ScaledThreshold](lean/TetraStereo/Combinatorics/ScaledThreshold.lean) verify arithmetic for parameter reductions. [ShiftIdeal](lean/TetraStereo/Combinatorics/ShiftIdeal.lean), [PivotTransfer](lean/TetraStereo/Combinatorics/PivotTransfer.lean), [PivotHeight](lean/TetraStereo/Combinatorics/PivotHeight.lean) and [RationalTransfer](lean/TetraStereo/Combinatorics/RationalTransfer.lean) give univariate algebra and transfer results under their input hypotheses. The upper transfer produces a solution over an algebraically closed field of characteristic zero. The reverse transfer starts from a rational solution.
- **Remaining proof obligation.** The determinant catalogue has many variables. A proof using the univariate transfer lemmas must supply the geometric reduction, the equations with their degree and height estimates, and the reconstruction in both directions. No numerical stabilization cutoff follows here.
