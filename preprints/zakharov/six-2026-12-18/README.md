# One exceptional direction in Zakharov’s stabilization problem

**Dimension six remains open.** Lean proves that stabilization is equivalent to the absence of a critical array with exactly *L*(6) + 1 labels. It also proves a replacement theorem that allows one exceptional direction.

[Proof guide](docs/papers/zakharov-descent/README.md) · [Formal status and open steps](docs/papers/zakharov-descent/FORMALIZATION.md) · [Lean equivalence](TetraStereo/Combinatorics/ZakharovSixWithFive.lean#L31) · [Reproduction](#reproduction)

Pick *p* vectors from a subset of a six-dimensional vector space over the field with *p* elements. Repetitions are allowed. How large can the set be if the only choices summing to zero repeat a single vector? [Zakharov’s Conjecture 1.6](https://arxiv.org/pdf/2002.09892#page=4) predicts that, for sufficiently large primes, this maximum equals the geometric maximum *L*(6).

## What the proof changes

A critical array is a possible obstruction with as many rational coordinates as possible. Replacing a remaining height by a rational coordinate while preserving the local tests contradicts this maximality. The [exchange theorem](TetraStereo/Combinatorics/ZakharovSixEscape.lean#L127) permits one arbitrary exceptional line when the other supports share a nonzero linear test. A second [replacement](TetraStereo/Combinatorics/ZakharovSixPyramidCover.lean#L58) permits an exceptional group with a binary reading and two rational layers. We do not know how to guarantee a replacement for every critical array.

| Argument | Checked conclusion | Inputs still needed |
|---|---|---|
| [Pyramid](docs/papers/zakharov-descent/escape.md) | [At most 44 middle labels](TetraStereo/Combinatorics/ZakharovSixPyramidCover.lean#L230) in the active-ground case | Maximal rank, grid and population bounds, a comparison using the entire ground, and side tests. The geometric reduction to 101 is a written proof. |
| [Tetrahedron](docs/papers/zakharov-descent/tetrahedron-binary.md) | [Exchange on four faces](TetraStereo/Combinatorics/ZakharovSixBinaryFaces.lean) with rational binary layers | Derive the local tests and rationality of the layers. A [Python check](validation/check_zakharov_binary_faces.py) reproduces the finite census separately. |
| [Four facets](docs/papers/zakharov-descent/quartet-cycle.md#removing-all-conditions-on-the-fifth-facet) | [At most *L*(6) labels](TetraStereo/Combinatorics/ZakharovSixFourFacets.lean) from the 53-site inventory | Site and load restrictions, line and hexagon exclusions and the *L*(5) bound on the fifth facet. |
| [Independent sign changes](docs/papers/zakharov-descent/signs.md) | [Four fixed tests cover all 16 square orders](TetraStereo/Combinatorics/ZakharovSixSignSquare.lean) and [the orbit count is at most 96](TetraStereo/Combinatorics/ZakharovSixSigns.lean#L747) under the reduced hypotheses | Derive the support rules and comparison data from the original array. |

## Lean entry points

* [ZakharovSix](TetraStereo/Combinatorics/ZakharovSix.lean) checks 231 distinct declarations with `assert_kernel_only`.
* [WithFive](TetraStereo/Combinatorics/ZakharovSixWithFive.lean) checks eight declarations. It supplies [dimension five](https://github.com/graviterra/mathematics/tree/af8beb815ae5986d55eb694288ff337e45ade589/preprints/zakharov/2026-12-15/) to prove the equivalence without assuming lower-dimensional stabilization.
* [WithSwitching](TetraStereo/Combinatorics/ZakharovSixWithSwitching.lean) checks three declarations. A [molecular frame theorem](TetraStereo/Combinatorics/UniversalPathLoop.lean#L60) assembles local rows when their scales agree around cycles. The bound requires matching rows that cover the exposed comparisons.

## Reproduction

From the extracted archive, run the following with Python 3.11 or later. The manifest covers the sources and evidence. The archive has a separate checksum in the distribution repository.

```sh
sha256sum --check --quiet SHA256SUMS
python3 -B validation/check_zakharov_binary_faces.py
python3 -B validation/check_zakharov_mixed_prism.py
```

The [tetrahedron run](checks/binary-faces.log) gives 44,438 ordered tables, 1,584 first edges and six surviving pairs in three rotations. The required opposite corner would have both three and six labels. The [small-prime check](checks/mixed.log) covers the cases 3, 5 and 7. Neither computation is used as a Lean axiom.

Follow the [bounded Lean instructions](docs/BUILDING.md) to inspect and reproduce the [joint plan](checks/public-plan.txt). It selects 548 project modules, including 470 files from the dimension-five proof, 54 dimension-six modules, 22 additional chemistry dependencies and the two wrappers. Three further Lean files in the library are references for the notes. The example under `validation/ring-chronology` is outside this selection.

The [focused build](checks/main-build.log) covers [65 modules](checks/main-plan.txt) with cached dependencies. The [three entry points](checks/public-lean.log) passed with warnings treated as errors and [ten modules](checks/public-replay.log) were replayed with Lean’s checker. These runs used an 8 GiB aggregate memory limit with swap disabled. Earlier records cover the [dimension-five cache](checks/verified-five.log) and the [switching dependencies](checks/switching-log). This evidence uses prepared dependency caches. It does not certify a clean build of all 548 modules.
