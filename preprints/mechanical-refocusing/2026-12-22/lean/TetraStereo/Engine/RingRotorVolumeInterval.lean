import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeClip

/-!
# Growth estimates on symmetric time intervals
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open Metric
open scoped NNReal
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {B R : ℝ} {A : ℝ → Y →L[ℝ] Y}


theorem operator_bound (ha : Continuous A) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (-R) R, ‖A t‖ ≤ K := by
  obtain ⟨k,hk⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    ha.continuousOn
  exact ⟨⟨max k 0, le_max_right _ _⟩,fun t ht => (hk t ht).trans (le_max_left _ _)⟩

theorem growth_bound {f w : ℝ → Y} {K : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (tr : t < R)
    (df : ∀ s ∈ Icc 0 t, HasDerivAt f (w s) s)
    (hb : ∀ s ∈ Icc 0 t, ‖w s‖ ≤ K * ‖f s‖) :
    ‖f t‖ ≤ ‖f 0‖ * Real.exp (K * R) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f' := w) (K := (K:ℝ)) (ε := 0)
    (HasDerivAt.continuousOn df) (fun s hs => (df s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    le_rfl (fun s hs => by rw [add_zero]; exact hb s (Ico_subset_Icc_self hs)) t ⟨ht,le_rfl⟩
  rw [sub_zero, gronwallBound_ε0] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left tr.le K.coe_nonneg)) (norm_nonneg _))

theorem growth_both {f w : ℝ → Y} {K : ℝ≥0} {t : ℝ} (ht : t ∈ Ioo (-R) R)
    (df : ∀ s ∈ Ioo (-R) R, HasDerivAt f (w s) s)
    (hb : ∀ s ∈ Ioo (-R) R, ‖w s‖ ≤ K * ‖f s‖) :
    ‖f t‖ ≤ ‖f 0‖ * Real.exp (K * R) := by
  rcases le_total 0 t with h | h
  · have sub : Icc 0 t ⊆ Ioo (-R) R := fun r hr =>
      ⟨by linarith only [hr.1,ht.2,h], hr.2.trans_lt ht.2⟩
    exact growth_bound h ht.2 (fun s hs => df s (sub hs)) (fun s hs => hb s (sub hs))
  · have sub : ∀ s ∈ Icc 0 (-t), -s ∈ Ioo (-R) R := fun s hs =>
      ⟨by linarith only [hs.2,ht.1],by linarith only [hs.1,ht.1,h]⟩
    have hneg := growth_bound (K := K) (R := R) (f := fun s => f (-s)) (w := fun s => -w (-s))
      (neg_nonneg.mpr h) (by linarith only [ht.1])
      (fun s hs => by
        simpa [Function.comp_def] using (df (-s) (sub s hs)).scomp s (hasDerivAt_id' s).neg)
      (fun s hs => by rw [norm_neg]; exact hb _ (sub s hs))
    simpa using hneg

assert_kernel_only operator_bound
assert_kernel_only growth_both

end TetraStereo.Engine.RingSaddle.Passage
end
