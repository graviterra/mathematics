import TetraStereo.Combinatorics.LossGridCode

/-! # Put all the codes for one alphabet on exactly the same support -/
namespace Graviterra.LossGrid
open CubeAdapt Fintype
open scoped Classical
noncomputable section
open Radix FrameRoute Filter Topology
variable {A : Type} [Fintype A] {P : ℝ → Setoid A}
namespace Code
variable (B : Code P) (c : Clock) (k : ℕ)
variable [Nonempty A]
variable {S : SignedSelection.Rules} (h : SignedSelection.Output S)
  (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "readout" => Passage.Series.reading (Passage.Family.series (Passage.universeOf h))

def package : Paths (c.Bits A) (fun l => c.width l (card A)) where
  ref _ := Equiv.refl _
  P := B.lift c
  path := B.is_path c
  rows := Rows.ofClock c (Fintype.card_pos (α := A)) (fun _ => Fintype.card_fin _)
    u (fun l => times (B.lift c l)) (B.envelope_exists c).choose_spec
  weights _ := rfl

def value := readout ((B.package c u).sample h (fun _ => 1))

lemma exact_stage : ((B.package c u).sample h (fun _ => 1)).atStage k =
    GridMetric.schedule h (u k) (B.chart c k).symm (B.scores c k) := by
  have e := B.is_path c k
  have w := e.reads (sorted (B.chart c k) (B.scores c k) (B.ordered c k))
  rw [Paths.exact_stage]
  change GridMetric.pathValue h (u k) (Equiv.refl _) (CubeChart.transport_path e 1) = _
  have q := FrameRoute.path_schedule h (u k) (Equiv.refl _) e w 1
  rw [← q,B.times_eq]
  rfl

#print axioms package
#print axioms value
#print axioms exact_stage
end Code
end
end Graviterra.LossGrid
