import TetraStereo.Combinatorics.LossPlacement
import TetraStereo.Combinatorics.CopyLayoutViews

/-! # The shared bit incidences suffice for every matrix rank

The paths need not be comparable. The graph of which local coordinates
are equal can itself vary with the stage.
-/
namespace Graviterra.LossGrid
open CubeAdapt Fintype Radix GridMetric SignedSelection Passage AlphabetPlacement
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S)
    {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {P : ∀ i, ℝ → Setoid (A i)} (p : ∀ i, Path (P i)) (c : ι → Clock)
    (v : ∀ i k, Fin ((c i).width k (card (A i))) ↪ ℕ)

variable [Fintype ι] (w : ∀ i k, Fin ((c i).width k (card (A i))) ↪ ℕ)

theorem coincidence_ranks (same : ∀ k i j a b, v i k a = v j k b ↔ w i k a = w j k b) :
    Sample.SameRanks (records h p c v) (records h p c w) := by
  choose g vis rest using fun k => CopyLayout.views (fun i => v i k) (fun i => w i k) (same k)
  apply Sample.from_action (Sample.action h g)
  intro i
  rw [Sample.action_read]
  apply congrArg
  apply Sample.stage_ext h
  exact fun k => reroute h (c i) (v i) (w i) (p i) k (g k) (vis k i) (rest k i)

#print axioms coincidence_ranks
end
end Graviterra.LossGrid
