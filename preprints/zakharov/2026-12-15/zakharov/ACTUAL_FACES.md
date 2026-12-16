# Tetrahedral facets from actual families

The proof in [GeoActualFit](../lean/TetraStereo/Combinatorics/GeoActualFit.lean) starts with a rational affine fit in model 8, the integer tetrahedron of side three. Here model 8 has the zero-based Lean identifier `Ten.model7`. Given `SolidClassification`, a rank-three base in a five-dimensional family with at least 43 labels has an oriented facet of mass at least 19 absent from the lift list. The witness supplies both the population chart and the rational formulas recovering the three original base rows.

The proof needs **no** list of outer-edge profiles and allows a centered triple with three labels at each site. The earlier [chart theorem](LARGE_FACES.md) uses stronger tests. The [spatial classification and the projection proofs](CLOSURE.md) supply the two inputs of this reduction.

## Why the weaker tests suffice

1. On any centered line the total mass is at most nine. At equality, endpoint counts agree modulo three, by [GeoLineCap](../lean/TetraStereo/Combinatorics/GeoLineCap.lean). Every line used is a verified midpoint identity in the actual chart.
2. If every facet has at most 18 labels, adding the four inequalities gives `2N + V ≤ 72 + O`, with N the total mass, V the sum at the four vertices and O the sum at the four centers. When N reaches 43, O is at least 14. Group the twelve directed edges by their second vertex. For each group, triple the sum of the three weights and add twice the sum of the three corresponding centers. The four scores sum to at least 171. Because any three centers total at least ten, a score exceeds 42 only for weights 1, 3, 3 with centers 3, 4, 4 in matching order, up to permutation. At least three groups must attain that exception. The facet with center 3 then has six directed edge weights summing to 18, already too large. [Column computation](../lean/TetraStereo/Combinatorics/GeoActualColumn.lean) and [counting argument](../lean/TetraStereo/Combinatorics/GeoActualBound.lean).
3. If some facet has at least 19 labels and all large facets are listed, choose one of maximum mass. Every one of the 2,604 raw rows, without discarding any for the earlier line tests, has a checked orientation among 446 representatives. For each representative and each of the five possible opposite vertex weights, Lean checks a branching proof. A branch partitions the 25 possible ordered pairs of weights along one edge. Empty branches terminate immediately. Otherwise an upper bound on the three side scores excludes a total of 43 at each leaf. [Verifier](../lean/TetraStereo/Combinatorics/GeoActualBits.lean) and [proof on actual charts](../lean/TetraStereo/Combinatorics/GeoActualLarge.lean).
4. The [carrier argument](../lean/TetraStereo/Combinatorics/GeoActualPlane.lean) identifies the facet mass with the number of actual labels having a certain coordinate zero. Two coordinates generate all base rows on that set, so the facet mass is at most L(4). For a putative counterexample with N greater than L(5), a nonconstant global normal exists. [GeoActualGain](../lean/TetraStereo/Combinatorics/GeoActualGain.lean) proves that every facet with at least 21 labels admits two gains. Consequently an unlisted facet without two gains must have 19 or 20 labels.

## The lift step

[GeoActualShadow](../lean/TetraStereo/Combinatorics/GeoActualShadow.lean) exposes the reduction as `Family.Base.unlisted_shadow`. On the unlisted facet either two gains are available or the facet table has a `Family.Shadow`. A shadow consists of 19 or 20 rows of one of the twelve models with an affine projection onto the facet. This is a statement about an integer array. Its hypotheses no longer involve primes, families or limits.

- [GeoActualTriangle](../lean/TetraStereo/Combinatorics/GeoActualTriangle.lean) bounds a four-dimensional family with a full hollow projection onto two rows by 18. At 19 a nine-label edge violates a coordinate sum congruence.
- [GeoActualLift](../lean/TetraStereo/Combinatorics/GeoActualLift.lean) cuts down to four dimensions and uses that bound. Without a second gain the cut has rank exactly three and no integral full hollow projection onto two rows. The three-dimensional covering hypothesis gives the twelve-model alternative.
- [GeoActualSite](../lean/TetraStereo/Combinatorics/GeoActualSite.lean) supplies capacities 2, 4 and 9 on all points, lines and planes certified by rational parametrizations. Every proper plane level with nine labels has coordinate sums divisible by three.
- [GeoActualProjection](../lean/TetraStereo/Combinatorics/GeoActualProjection.lean) obtains a rational affine formula for each projected row and proves that the first two projected coordinates are independent modulo constants. The tally on the restricted labels recovers the original oriented facet exactly.

## Why a second gain is impossible here

[The mask certificates](../lean/TetraStereo/Combinatorics/GeoReducedCert.lean) give a signed representation of the center and three corrections for each of 57 sufficient patterns. A correction adds a corner while keeping the average at the center. Each extra site tripled is an integer sum of three corners, so the same corrections suffice for every additional site. [Transfer to actual labels](../lean/TetraStereo/Combinatorics/GeoReducedGood.lean) accounts for multiplicities.

Of the 1,024 subsets of the ten sites of a face, every pattern avoiding these certificates is contained in one of [fourteen masks](../lean/TetraStereo/Combinatorics/GeoPairMask.lean). Pair two such masks on adjacent faces. In 49 ordered cases no shared site remains. For the other 147 cases, [weighted covers](../lean/TetraStereo/Combinatorics/GeoPairCheck.lean) rule out a total above $L(5)$. Each uses points, lines and planes with costs 4, 9 and $L(4)$ respectively. The proof uses both $L(5)≥42$ and $L(5)≥2L(4)$.

Thus on any occupied intersection at least one incident face gains a row. [Gluing](../lean/TetraStereo/Combinatorics/GeoReducedGlue.lean) can replace a face without a gain by the necessary portion over the center. If an original facet had two gains, the other three necessary portions would suffice to finish the lift. The hypothetical failure therefore excludes a second gain on any original facet.

[FiveReduction](../lean/TetraStereo/Combinatorics/FiveReduction.lean) now forces a shadow. [Filtering](solid/FILTER.md) eliminates all but seven combinations of model and mass. [The seven model checks](CLOSURE.md#seven-projection-checks) put every such projection in the list, contradicting its absence.

## Matching the independent lift enumeration

The study's `lifts.py` uses integer weights on the distinct model points. A ticket can represent every listed point, line or plane by taking independent difference vectors as axes and clearing the denominators of the coordinates of the other sites. Thus the support of a shadow cannot lie in any plane, because a plane has capacity nine. This gives the four affinely independent occupied sites used for interpolation. A plane at capacity is automatically a proper plane level since there are at least 19 labels.

The generated-coordinate equations imply that all labels at one site have identical projected coordinates. The Python triangle list uses lexicographic order. To match the Lean order A, AB, BA, B, AC, O, BC, CA, CB, C, project onto **(c, b)** in Python. The relation `c = 3 − a − b` preserves independence of the selected pair. Both orders are included by the interpolation loop.

The independent rational covering bounds at model indices 1 through 12 (one-based) are 16, 58/3, 20, 75/4, 16, 18, 16, 64/3, 19, 20, 19, 19. This leaves seven models at mass 19 and three at mass 20. The optional integer pruning weights at index 4 have minimum coverage four, so they cannot be used with a sixfold covering threshold. The enumeration skips that model at both masses by the rational bound 75/4. These observations audit the link to the enumeration. They do not formalize the enumeration in Lean.

## Reproduce the generated inputs

The following commands run from the package root with Python 3.10 or later and the standard library. They use the existing [table reader](check_spokes.py), [packing functions](generate_face.py) and the two text files under [tables](tables). The outputs are compared with the archived Lean modules. No Lean build runs here.

```bash
set -euo pipefail
dest=$(mktemp -d)
python3 -B zakharov/actual_fast.py >"$dest/GeoActualFast.lean"
python3 -B zakharov/actual_catalog.py zakharov/tables >"$dest/GeoActualCatalog.lean"
python3 -B zakharov/actual.py zakharov/tables "$dest"
for file in "$dest"/*.lean; do
  cmp "$file" "lean/TetraStereo/Combinatorics/${file##*/}"
done
```

The final generator prints `roots 446`. The ten generated files contain only proposed data or claims with proofs checked by Lean. Python chooses search branches and precomputes masks. The formal proof independently checks coverage of the supplied lift list, all low and high score contributions, each decision tree and the geometric implication. This does not certify the lift list as an exhaustive classification of geometrically realizable facets.
