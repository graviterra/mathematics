# Checking the variance and the six-spin display

[Manuscript](manuscript.pdf) · [Historical scope](precedent.md) · [Independent calculation](check_v6_variance.py) · [Results](checks.txt)

## What was verified

The distribution contains 21 selected Lean modules and 201 local supporting modules. The [target hashes](lean/checked-targets.sha256) identify the 21 files matched byte for byte with successful bounded development builds. The targets contain 126 `assert_kernel_only` checks, allowing the standard principles `propext`, `Classical.choice` and `Quot.sound`. These are checks on named declarations, not a count of independent results. Builds used the existing development cache with 4 GiB aggregate memory and zero swap per process tree.

[Planning against the public checkout](lean/plan.txt) selected the same 222 modules. Eight supporting OneCenter files are public copies with differences in comments from the development sources. The distribution has not undergone a fresh, independent compilation of all dependencies. Chemical identifications and transcriptions of external articles are outside Lean.

## Where to look

All names below are in `TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin`. The principal namespace is `Octahedron`. File links go to the supplied sources.

| Question | Formal result |
|---|---|
| How do the four rings give one vector? | [Octahedron](lean/TetraStereo/Combinatorics/UniversalMolResonanceOctahedron.lean) checks the eight canonical matchings, four walks, the Vandermonde identity and a nonzero component. |
| How much information do the coefficients lose? | [OctahedronKernel](lean/TetraStereo/Combinatorics/UniversalMolResonanceOctahedronKernel.lean) proves `same_iff` and the two-complete-rows criterion. |
| Which subgraphs retain ambiguity? | [OctahedronDeletion](lean/TetraStereo/Combinatorics/UniversalMolResonanceOctahedronDeletion.lean) and [OctahedronCount](lean/TetraStereo/Combinatorics/UniversalMolResonanceOctahedronCount.lean) prove the opposite-edge rule, two-edge perturbation formula and 19 surviving subgraphs. |
| What makes the state stationary? | [Exchange](lean/TetraStereo/Combinatorics/UniversalMolResonanceExchange.lean) proves the residual and `eigen_iff` for twelve arbitrary weights. |
| How far is a model from stationarity? | [ExchangeVariance](lean/TetraStereo/Combinatorics/UniversalMolResonanceExchangeVariance.lean) computes the Gram matrix, norm, mean and variance. [ExchangeDistance](lean/TetraStereo/Combinatorics/UniversalMolResonanceExchangeDistance.lean) proves `pythagoras`, `minimum`, `unique` and `closest`. Only the twelve physical coordinates enter the distance. |
| What does the tetrahedron count? | [Circulation](lean/TetraStereo/Combinatorics/UniversalMolResonanceCirculation.lean) identifies the directed graph, proves the divergence criterion and counts 152 stationary masks, seven also ambiguous. |
| Is this an earlier state? | [HexagonPrecedent](lean/TetraStereo/Combinatorics/UniversalMolResonanceHexagonPrecedent.lean) checks Deb and Ghosh’s two translation orbits, the action of the missing diameters and their energy. |
| How was the display tested? | [SingletAudit](lean/TetraStereo/Combinatorics/UniversalMolResonanceSingletAudit.lean) checks the proposed state and exhibits a one-row obstruction. [SupportRank](lean/TetraStereo/Combinatorics/UniversalMolResonanceSupportRank.lean) proves that the raising map has trivial kernel on every subset of the twelve transcribed strings, including for complex amplitudes. |
| Can the energy in Eq. (24) be a singlet? | [SingletBasis](lean/TetraStereo/Combinatorics/UniversalMolResonanceSingletBasis.lean) eliminates fifteen amplitudes. [SingletWitness](lean/TetraStereo/Combinatorics/UniversalMolResonanceSingletWitness.lean) constructs five vectors. [SingletPlanes](lean/TetraStereo/Combinatorics/UniversalMolResonanceSingletPlanes.lean) proves `energy24_iff` over real amplitudes, excludes both examples for all uniform fields and compares Eq. (22) in panel (d). [SingletGram](lean/TetraStereo/Combinatorics/UniversalMolResonanceSingletGram.lean) verifies the overlap and shifted Hamiltonian entries in the five original modes. |
| Is the state a ground state? | [Trial](lean/TetraStereo/Combinatorics/UniversalMolResonanceTrial.lean) gives an exact lower trial energy at the specified zero-field example. |

The second column in the manuscript and Python calculation is twice mode 1 minus mode 2, with indices starting at zero. This column operation diagonalizes the shifted form. The modes are nonorthogonal. The characteristic polynomial, inertia argument and extension to complex amplitudes in Sections 9–10 are mathematical consequences in the text. The seven magnetization nullities at zero field are a separate exact computation.

The remaining five targets supply related examples on [phosphorus](lean/TetraStereo/Combinatorics/UniversalMolResonancePhosphorus.lean), [a tetrahedron](lean/TetraStereo/Combinatorics/UniversalMolResonanceTetrahedron.lean), [P₄ orbitals](lean/TetraStereo/Combinatorics/UniversalMolResonancePhosphorusOrbitals.lean), [a rhodium cluster](lean/TetraStereo/Combinatorics/UniversalMolResonanceRhodium.lean) and [haydeeite](lean/TetraStereo/Combinatorics/UniversalMolResonanceHaydeeite.lean). See [the companion note](ring-edge-singlets.md) for their different physical assumptions.

## Independent replay

Run these commands from the extracted package. Python 3.10 or later is sufficient. Integrity checks and the rational computation do not invoke Lean.

```sh
sha256sum --check SHA256SUMS
(cd lean && sha256sum --check checked-targets.sha256)
python3 -B check_v6_variance.py
```

The script builds the operators from the spin-flip and diagonal rules. It checks every covariance entry, the binary classification and the restricted raising rank. It also checks the one-dimensional eigenspace at the illustrative parameter point using exact rational elimination. **That last multiplicity is a computational result.** The coefficient -2758 is the eigenvalue in units of one fortieth of a kelvin after dividing the Hamiltonian by the Boltzmann constant.

For an independent check on the transcription obtain [the v1 source archive](https://arxiv.org/src/2011.12266v1). The package intentionally omits the external article and its source. Extract only the indicated member, into a fresh file. The script pins the SHA-256 of the unmodified TeX member and compares the displayed strings in Eq. (23) with the table. The exchange classes in Eq. (1) and energy in Eq. (24) were transcribed manually.

```sh
tar -xOf source.tar manuscript.tex > tp-v1.tex
python3 -B check_v6_variance.py --source tp-v1.tex
```

## Rechecking Lean

Use a matching [Stereolib checkout](https://github.com/graviterra/stereolib) with its [build guide](https://github.com/graviterra/stereolib/blob/main/BUILDING.md) and pinned dependencies. From the checkout root use the path of the extracted target manifest and inspect the focused plan.

```sh
sha256sum --check /path/to/lean/checked-targets.sha256
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalMolResonanceCirculation \
  --module TetraStereo.Combinatorics.UniversalMolResonanceSupportRank \
  --module TetraStereo.Combinatorics.UniversalMolResonanceTrial \
  --module TetraStereo.Combinatorics.UniversalMolResonanceHexagonPrecedent \
  --module TetraStereo.Combinatorics.UniversalMolResonanceRhodium \
  --module TetraStereo.Combinatorics.UniversalMolResonanceHaydeeite \
  --module TetraStereo.Combinatorics.UniversalMolResonanceSingletPlanes \
  --module TetraStereo.Combinatorics.UniversalMolResonanceSingletGram
```

Confirm the 21 targets are in the selection. For actual elaboration use that selection in build mode under an enforced aggregate memory limit including every descendant, as in the build guide. If the limit is unavailable stop after the plan check. A cached result and a fresh compilation are different kinds of evidence.
