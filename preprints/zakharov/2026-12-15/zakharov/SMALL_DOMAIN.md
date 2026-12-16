# From arbitrary hollow arrays to twelve levels

[Main statement](../lean/TetraStereo/Combinatorics/FivePoints.lean) · [Checkpoint](../README.md) · [Replay](../REPLAY.md)

A hollow integral array has no integral average using strictly positive real weights on every label. Fullness means the coordinate rows and the constant row are independent over the rationals. If the number of distinct sites is at least nine, the [classification input](../lean/TetraStereo/Combinatorics/GeoSolid.lean) asks for one of two outcomes. An integral affine map to two independent coordinates can have hollow image. Alternatively, each original coordinate must be recoverable by a rational affine function on a labelling by one of the twelve models.

The [bounded test](../lean/TetraStereo/Combinatorics/GeoPointDomain.lean) is sufficient for that input. The final proof takes a different path through the same geometry. It [controls entire height intervals](CLOSURE.md#controlling-the-height) instead of enumerating every point array.

## The half-lattice argument

In doubled coordinates the excluded points for a half-integral planar polygon have both coordinates even. The five possible covering shapes are the strip and four compact shapes in [Averkov, Krümpelmann and Weltge, Theorem 4](https://arxiv.org/pdf/1509.05200#page=10). The [Lean proof](../lean/TetraStereo/Combinatorics/GeoHalfPlane.lean) derives the covering statement for arrays without assuming their classification theorem.

1. [Choose a shortest vertical direction](../lean/TetraStereo/Combinatorics/GeoHalfAxes.lean). By a shear and reflection, the horizontal displacement between selected bottom and top labels is between zero and half their vertical separation. Even translations normalize the bottom label.
2. [Each even interior line](../lean/TetraStereo/Combinatorics/GeoHalfLine.lean) cuts all crossing segments within a single interval between successive even integers. A cut at distance at least five from either end would force the horizontal width below the vertical width. This [bounds the width by ten](../lean/TetraStereo/Combinatorics/GeoHalfBound.lean).
3. [Two cuts](../lean/TetraStereo/Combinatorics/GeoHalfHigh.lean) suffice to exclude widths five through ten across 108 normalized endpoint frames. In the smaller widths, either a strip works directly or [32 combinations of endpoints and bands](../lean/TetraStereo/Combinatorics/GeoHalfGrid.lean) suffice. When a site occurs, [the tree verifier](../lean/TetraStereo/Combinatorics/GeoHalfTree.lean) removes incompatible sites. Its leaves give a shorter direction or an integral coordinate change into a stated shape.

For three-dimensional arrays of width two the doubled middle section consists of sums of points at complementary heights. [Fullness](../lean/TetraStereo/Combinatorics/GeoMidSlice.lean) follows by lifting an affine relation to the original array. Hollowness follows by averaging the two marginals of positive weights. [The triangle](../lean/TetraStereo/Combinatorics/GeoSliceTriangle.lean) and [strip](../lean/TetraStereo/Combinatorics/GeoMid.lean) have direct arguments. For the other compact cases, a shear gives [78 regions](../lean/TetraStereo/Combinatorics/GeoSliceSweep.lean) with checked changes of coordinates. Thus **width at most two is settled** for the classification used here.

## Where the third coordinate goes

More than eight distinct sites force a pair of the same parity. [An integral change of coordinates](../lean/TetraStereo/Combinatorics/GeoTallMove.lean) puts these sites on a vertical line at least two units apart, with the lower one at the origin. A positive planar average with two even coordinates could be halved. Distributing the other half of its weight along the selected segment permits an integral height. Hollowness forbids that. The planar half-lattice result now applies to this projection.

A strip is already settled. On each compact chart, [the point and area checks](../lean/TetraStereo/Combinatorics/GeoTinyArea.lean) give the following bounds. Area here means twice ordinary triangle area.

| Doubled chart | Integer sites | Maximum area | Maximum Manhattan distance |
|---|---:|---:|---:|
| Standard triangle | 15 | 16 | 8 |
| Diamond | 13 | 8 | 4 |
| Compact triangle with parameter 1 | 16 | 18 | 6 |
| Compact triangle with parameter 2 | 13 | 16 | 6 |

The [support trees](../lean/TetraStereo/Combinatorics/GeoTinyMask.lean) cover 114,688 subsets across these lists. They either supply a direction of width at most two or choose an occupied triangle with an integral point strictly inside it. Write $D$ for the positive doubled area. The three barycentric numerators of the interior point are positive integers summing to $D$. For every further site, its three signed numerators are at most seven times the corresponding interior numerators.

This last inequality permits a [mixture](../lean/TetraStereo/Combinatorics/GeoTinyGapMix.lean) at the interior point giving weight at least one seventh to any selected label. Averaging over those mixtures gives a strictly positive one. [All possible heights](../lean/TetraStereo/Combinatorics/GeoColumn.lean) at this horizontal point now lie in one closed unit interval. Otherwise interpolation would produce an integral point using strictly positive weights on the full array.

Subtract the affine plane interpolating the three anchor heights. Each mixture differs from that plane by one seventh of the selected label’s vertical error. Consequently [the errors differ by at most seven](../lean/TetraStereo/Combinatorics/GeoTinyGap.lean). Rounding both slopes to the nearest integers increases the range by at most four, using the horizontal diameter bound. The [integral shear and translation](../lean/TetraStereo/Combinatorics/GeoTinyHeight.lean) therefore place every height between 0 and 11 inclusive.

## A separate triangle at each site

For a single horizontal site the triangle can be chosen specifically for that site. [A second set of trees](../lean/TetraStereo/Combinatorics/GeoPointMask.lean) gives a coefficient of three in place of seven for the chosen site. Start with a mixture giving one selected label at least one third. Transfer one third to a second label over the same site. The two mixtures have the same planar average. Their [height difference is at most three](../lean/TetraStereo/Combinatorics/GeoPointGap.lean). After [removing duplicate sites](../lean/TetraStereo/Combinatorics/GeoBoxSites.lean), at most four labels lie above each of sixteen horizontal sites. This gives the bound of 64.

[GridSolid](../lean/TetraStereo/Combinatorics/GridSolid.lean) proves the required classification for arbitrary eligible arrays. The four masks alone record only horizontal presence. The height argument supplies the extra information.
