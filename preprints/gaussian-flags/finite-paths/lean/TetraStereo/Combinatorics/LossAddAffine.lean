import TetraStereo.Combinatorics.LossGridReading

/-! # Intrinsic nonnegative dilation and the zero path

Pair losses alone determine the scaling action, even if all the
original levels collapse to one at zero.
-/
namespace Graviterra.LossGrid
open Radix Fintype GridMetric SignedSelection ChainFactor
open scoped NNReal
noncomputable section
variable {A : Type} [Fintype A] [Nonempty A] {P Q : ℝ → Setoid A}
  {S : Rules} (h : Output S) (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "G" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))

theorem loss_scale (p : CubeAdapt.Path P) (q : CubeAdapt.Path Q) (a : ℝ≥0)
    (mul : ∀ x y, x ≠ y → loss Q x y = a * loss P x y) :
    reading h c u q = scale (G) a (reading h c u p) := by
  obtain ⟨X⟩ := exists_code p
  have eq := ext_loss q (X.rescaled a).reads.path
    (fun x y ne => (mul x y ne).trans (X.rescaled_loss a x y ne).symm)
  subst Q
  rw [via h c u p X,via h c u q (X.rescaled a)]
  exact Code.value_rescaled c h u X a

theorem loss_zero (p : CubeAdapt.Path P) (zero : ∀ x y, x ≠ y → loss P x y = 0) :
    reading h c u p = origin (G) := by
  have e := loss_scale h c u p p 0 (fun x y ne => by simp [zero x y ne])
  exact e.trans (scale_nonpos (G) le_rfl _)

theorem dilation (p : CubeAdapt.Path P) {a : ℝ} (ha : 0 < a) :
    reading h c u (CubeChart.affine_path p ha 0) = scale (G) a (reading h c u p) := by
  apply loss_scale h c u p (CubeChart.affine_path p ha 0) ⟨a,ha.le⟩
  intro x y ne
  apply eq_of_forall_le_iff
  intro t
  rw [loss,(CubeChart.affine_path p ha 0).separation _ _ ne]
  change ¬(P ((t-0)/a)).r x y ↔ t ≤ a * loss P x y
  rw [sub_zero,← p.separation _ _ ne,div_le_iff₀ ha,mul_comm,loss]

#print axioms loss_scale
#print axioms loss_zero
#print axioms dilation
end
end Graviterra.LossGrid
