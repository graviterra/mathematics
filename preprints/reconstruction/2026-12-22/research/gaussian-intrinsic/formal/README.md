# Graviterra | Lean verification of the Gaussian scalar arguments

[Current checkpoint](../CHECKPOINT.md) · [Read the result](../BRIDGE.md) · [Main theorem](TetraStereo/Gaussian/ScalarIntrinsic.lean) · [Plan](evidence/seven/plan.log) · [Source hashes](evidence/seven/sources.sha256) · [Build and kernel replay](evidence/seven/replay.log)

**The exchange on the original Gaussian function space has passed kernel replay.** All 84 local modules in its dependency chain built from one clean source snapshot. Each module then ran separately through `leanchecker -v`. All 332 explicit axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. Lean 4.28.0 used the pinned Mathlib dependencies. The aggregate cap was 5 GiB with swap disabled. Recorded peaks were 736,010,240 bytes and zero swap. The replay checks the local proofs against the imported dependencies.

## The concrete theorem

| Claim | Lean entry point |
|---|---|
| The exchange for every cofinal ultrafilter and all but countably many ordinary scalars | [Seven.main](TetraStereo/Gaussian/ScalarIntrinsic.lean) |
| Avoiding any further countable set, and a closed existence theorem | [Seven.avoid and Seven.unconditional](TetraStereo/Gaussian/ScalarIntrinsic.lean) |
| Reversal of centrality with identical old predicates and ranks | [Gaussian.reversal](TetraStereo/Gaussian/ScalarRealization.lean) |
| Trivial intersection with every observed partial graph, bijectivity for total graphs, normalized difference rank one, graph distance two | [Gaussian.old_relation, observed_gap, ordinary_gap and central_gap](TetraStereo/Gaussian/ScalarMaximal.lean) |
| The 168 binary frames, action, occupancy permutation and normalization | [Group](TetraStereo/Gaussian/ScalarBinary.lean) · [Action](TetraStereo/Gaussian/ScalarRegularAction.lean) · [Scores](TetraStereo/Gaussian/ScalarOccupancy.lean) |
| Countable catalogue and passage to all depth-dependent weighted cuts | [Shear.catalogue_dense](TetraStereo/Gaussian/ShearCatalogue.lean) · [Gaussian.all_cuts](TetraStereo/Gaussian/ScalarCatalogue.lean) |
| Rational operations in every arity and rank closure of the observation diagram | [Matrix rules](TetraStereo/Gaussian/ScalarMatrixRules.lean) · [Generation](TetraStereo/Gaussian/ScalarGenerated.lean) · [Score diagram](TetraStereo/Gaussian/ScalarObserved.lean) |
| Literal arithmetic predicates, simultaneous readouts, cosets and self-doubling | [Geometry](TetraStereo/Gaussian/HatGeometry.lean) · [Ranks](TetraStereo/Gaussian/HatTable.lean) · [Doubling](TetraStereo/Gaussian/HatDouble.lean) |
| The cubic orbit, rational square calculation and lift to a single involution | [Orbit](TetraStereo/Gaussian/ScalarCubic.lean) · [Exchange](TetraStereo/Gaussian/ScalarDirect.lean) · [Involution](TetraStereo/Gaussian/ScalarInvolution.lean) |

The proof uses a larger test family containing the intended seven readings. It proves exchange, preservation and separation for that family. This implication goes in the needed direction for every smaller family. It does not equate the centers of the two diagrams. The [scope discussion](../BRIDGE.md#exactly-what-is-observed) spells out the coordinate conventions. The ordinary field is the fraction field of the inverse limit of dyadic residues.

## Replaying the main theorem

Use a prepared TetraStereo checkout with the pinned packages. Read `docs/BUILDING.md` first. Run the first block at its root and inspect the plan for the 84 local targets. The wrapper checks the imported Mathlib cache and the helper's selection before building. It creates a separate directory in `tmp/` for each invocation.

```bash
formal=output/gaussian-intrinsic/formal
mapfile -t modules < <(awk '/^  TetraStereo[.]Gaussian[.]/{sub(/^  TetraStereo[.]Gaussian[.]/,"");print}' "$formal/evidence/seven/plan.log")
(cd "$formal" && sha256sum --check evidence/seven/sources.sha256)
bash "$formal/replay.sh" "$PWD" "${modules[@]}"
```

After checking the plan, the following command performs the bounded build and independent replay of each named module.

```bash
bash "$formal/replay.sh" "$PWD" --run "${modules[@]}"
```

## Earlier algebraic snapshot

**Verified snapshot** · Lean 4.28.0 · [Plan](evidence/algebraic/plan.log) · [Source hashes](evidence/algebraic/sources.sha256) · [Build and kernel replay](evidence/algebraic/replay.log)

All **seventeen** local modules compiled in an isolated project using the prepared Mathlib cache. Each local module separately passed `leanchecker -v` on the same source snapshot. The 76 explicit axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. There are no admitted proofs or new axioms in these modules. Aggregate memory was bounded at 5 GiB with zero swap allowance. Observed peak usage was 519,716,864 bytes and swap peak zero. The replay concerns the named local modules and uses the pinned dependencies. Earlier receipts cover smaller subsets.

### Scope of the earlier snapshot

This earlier chain proves an abstract version of [conjugacy by matching ranked predicates](../CONJUGACY.md#1-lifting-a-whole-table-isomorphism-to-vectors). Start with two interpretations of the same language. Give each a rank geometry with finite product and projection laws, and a large supply of vectors in each unary predicate whose finite tuples satisfy exactly the tests containing the full product. Require common unary order and meets, conjunction, coordinate substitution, projection, linear operations and compactness for directed systems of nonempty cosets.

| Source | Kernel-checked conclusion |
|---|---|
| [ScalarWitness](TetraStereo/Gaussian/ScalarWitness.lean) | A shared tuple of $p$ parameters and one origin pays for every vertical rank deficit. Their sum over any finite list of distinct indices is at most $p+1$. Each rejected index can be assigned a strictly positive charge. |
| [ScalarFibres](TetraStereo/Gaussian/ScalarFibres.lean) | Projection, conjunction and coset compactness transfer all positive constraints. A reverse transfer proves that a new membership forces strict loss of direction. Independent readouts give a family of proposals with the required charges. |
| [ScalarMatch](TetraStereo/Gaussian/ScalarMatch.lean) | Under the proposal hypotheses, countable support of deficits permits extension at any stage below an uncountable cardinal $\kappa$. Recursion on its initial ordinal gives a total match without assuming regularity. Linear tests turn it into a linear equivalence. |
| [ScalarLift](TetraStereo/Gaussian/ScalarLift.lean) | The geometric models supply those hypotheses in both directions. The theorem `lift` gives **one** linear equivalence preserving and reflecting all finite-arity labels and intertwining all paired operator graphs. The formal statement starts with an empty match. |
| [ScalarExchange](TetraStereo/Gaussian/ScalarExchange.lean) | When the two graph lists are matched in both orientations, the double carries an involution exchanging both lists and preserving every common predicate. A conjugator taking a moved operator to a central one cannot preserve the ambient operator family. |

The following modules support the quantitative and realization arguments.

| Source | Kernel-checked conclusion |
|---|---|
| [ScalarOrbit](TetraStereo/Gaussian/ScalarOrbit.lean) | Pairwise separation, commuting comparison and an infinite orbit give a bijective difference with full normalized image rank one under the stated rank and graph hypotheses. |
| [ScalarPencil](TetraStereo/Gaussian/ScalarPencil.lean) | The rank-nullity calculation, nested kernel bound and total absolute specialization error for a projected kernel pencil, including the mean-error corollary. |
| [ScalarDensity](TetraStereo/Gaussian/ScalarDensity.lean) | A continuous additive bijection of a complete metric group with the given small-image witnesses forces every dense set to contain an injection of binary sequences. |
| [ScalarTower](TetraStereo/Gaussian/ScalarTower.lean) | A telescoping sum on independent iterates gives the discontinuity witnesses under the stated tower and support assumptions. |
| [ScalarBlocks](TetraStereo/Gaussian/ScalarBlocks.lean) | The block mass bound, independence of the iterates from selected sections and continuity imply the density obstruction. Measurable choice of those sections is supplied in the written proof. |
| [ScalarSquare](TetraStereo/Gaussian/ScalarSquare.lean) | The [two-variable averaging argument](../DIRECT.md) from one-variable variation bounds. Outside a countable set of candidates, all joint ranks in a countable test list agree under exchange. |
| [ScalarCauchy](TetraStereo/Gaussian/ScalarCauchy.lean) | The vector-valued Cauchy transformation is injective at two disjoint lists of distinct points. It transports the pooled witnesses after imposing their one sum constraint. |
| [ScalarDegree](TetraStereo/Gaussian/ScalarDegree.lean) | Under the specified rank and specialization hypotheses, $d(k-b)\le h$ and the [lower bounds for the relation and total-map errors](../DEGREE.md). The generic agreement of a total map vanishes under the translated-eigenspace assumptions. |
| [ScalarPacking](TetraStereo/Gaussian/ScalarPacking.lean) | Given an injective old encoding linear over the scalar field, the $h$ graph conditions implement all $d$ successive powers. The partial rational graph, its extension by zero and the exact error range follow under the indicated nonvanishing hypotheses. |
| [ScalarAdjoint](TetraStereo/Gaussian/ScalarAdjoint.lean) | The [rank bound and the adjoint tradeoff](../DUALITY.md) in a ranked ring with involution, the two complementary projection calculations and the description of the region by mixtures of the four vertices. |
| [ScalarMatrices](TetraStereo/Gaussian/ScalarMatrices.lean) | Commuting matrix units extend the coefficient action to a finite free algebra by its regular representation. The extension remains in a specified subring and commutes with unused systems. |
| [ScalarAlgebraic](TetraStereo/Gaussian/ScalarAlgebraic.lean) | For an arbitrary algebraic field extension, a supply of matrix units indexed by its elements with commutation across distinct indices gives an injective extension of the action. The theorem `lift` includes the maximality argument. |

For the [Gaussian application](../FULL-BLOCK-LIFT.md) one may choose the subring generated by the base action and the supplied systems. This keeps the resulting operators identical on the frame components. The construction of the supply on exterior tensor slots and the realization of the four tradeoff vertices are written steps.

### Boundaries of this earlier snapshot

At that stage the Gaussian realization, identification of its center, independent arithmetic readouts, specialization of the hypotheses to the actual cuts, calculation of the field diagrams, splitting of the function domain, the extension to 168 summands, the existence of old summands and encodings of prescribed local rank, and the passage to all completed relations were written arguments. So were the module classifications, multiplicity and counterexample results. In particular the Lean theorem names do not assert a finished formalization of the Gaussian application. See the [proof guide](../INDEX.md).

### Reproduction of the earlier snapshot

Use the prepared TetraStereo checkout with the pinned packages and existing cache. From its root, after reading `docs/BUILDING.md`, run the plan first, inspect the seventeen local modules, then run the bounded replay. The wrapper checks the plan again before building and requires an enforced aggregate cgroup. It never requests an umbrella target.

```bash
modules=(ScalarOrbit ScalarPencil ScalarDensity ScalarTower ScalarBlocks
         ScalarMatch ScalarWitness ScalarFibres ScalarLift ScalarExchange
         ScalarCauchy ScalarDegree ScalarSquare ScalarPacking
         ScalarAdjoint ScalarMatrices ScalarAlgebraic)
bash output/gaussian-intrinsic/formal/replay.sh "$PWD" "${modules[@]}"
bash output/gaussian-intrinsic/formal/replay.sh "$PWD" --run "${modules[@]}"
(cd output/gaussian-intrinsic/formal && sha256sum --check evidence/algebraic/sources.sha256)
```

Each run writes a fresh isolated directory under `tmp/`. It does not replace these receipts.
