import TetraStereo.Combinatorics.SeedAssembly
import TetraStereo.Combinatorics.SeedTriples
import TetraStereo.Combinatorics.GridMetricCopy

/-! The external interface has no approximation, harmonic alignment,
Gaussian marginal or finite-search hypotheses. Witness construction is
internal from here on. This file does not instantiate Base. -/
namespace Graviterra.Seed.Base
open RankForcing SignedSelection
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W] {T : Table U W}
    (B : Base T)
include B

theorem finite : SignedSelection.feasible :=
  B.stage.finite B.triples B.align

theorem selected : ∃ S : Rules, ∃ h : Output S, Pairs S ∧
    ∀ s, GridMetric.total h s 1 = GridMetric.total h s SignedOrbit.gate :=
  GridMetric.selected_gate B.finite

#print axioms finite
#print axioms selected
end
end Graviterra.Seed.Base
