import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeInterval

/-!
# Existence on arbitrary finite intervals for time-dependent linear systems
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


theorem operator_lipschitz {T : Y →L[ℝ] Y} {K : ℝ≥0} (h : ‖T‖ ≤ K) :
    LipschitzWith K T := T.lipschitz.weaken (show ‖T‖₊ ≤ K from h)

theorem variation_span [FiniteDimensional ℝ Y] (ha : Continuous A) (y : Y) (hr : 0 < R) :
    ∃ f : ℝ → Y, f 0 = y ∧
      ∀ t ∈ Ioo (-R) R, HasDerivAt f (A t (f t)) t := by
  obtain ⟨K,hk⟩ := operator_bound ha R
  let B := ‖y‖ * Real.exp (K * R)
  have hb : 0 ≤ B := by unfold B; positivity
  let L : ℝ≥0 := ⟨K * (B+1),by positivity⟩
  let a : ℝ≥0 := ⟨R * L, by positivity⟩
  let G := fun t x => A t (clip B x)
  have hl : LocallyLipschitz (clip (Y := Y) B) := taper_mul B (g := id) LipschitzWith.id.locallyLipschitz
  obtain ⟨D,hd⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall y (a : ℝ)) hl.locallyLipschitzOn
  let t₀ : Icc (-R) R := ⟨0,neg_nonpos.mpr hr.le,hr.le⟩
  have picard : IsPicardLindelof G t₀ y a 0 L (K*D) := by
    refine ⟨fun t ht => (operator_lipschitz (hk t ht)).comp_lipschitzOnWith hd,
      fun x _ => (ha.clm_apply (continuous_const (y := clip B x))).continuousOn,?_,?_⟩
    · intro t ht x _
      exact ((A t).le_opNorm _).trans
        (mul_le_mul (hk t ht) (clip_bound hb _) (norm_nonneg _) K.coe_nonneg)
    · simp [t₀,a,mul_comm]
  obtain ⟨f,init,der⟩ := picard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change f 0 = y at init
  have df : ∀ s ∈ Ioo (-R) R, HasDerivAt f (G s (f s)) s :=
    fun s hs => (der s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  refine ⟨f,init,fun t ht => ?_⟩
  have h := growth_both (w := fun s => G s (f s)) (K := K) ht df
    (fun s hs => ((A s).le_opNorm _).trans (mul_le_mul (hk s (Ioo_subset_Icc_self hs))
      (clip_norm B _) (norm_nonneg _) K.coe_nonneg))
  rw [init] at h
  simpa only [G,clip_eq (show ‖f t‖ ≤ B from h)] using df t ht

assert_kernel_only variation_span

end TetraStereo.Engine.RingSaddle.Passage
end
