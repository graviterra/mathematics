import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeDivergence

/-!
# Nonpositive divergence gives nonpositive spherical flux
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace ContDiff



variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : X → X} {V : X → ℝ} {τ E : ℝ}
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- A continuous radial average is detected by compactly supported positive tests. -/
theorem radial_sign [Nontrivial X] {f : X → ℝ} (c : Continuous f)
    (h : ∀ (w : ℝ → ℝ) (b : ℝ), Continuous w → (∀ t, b ≤ t → w t = 0) → 0 ≤ w →
      (∫ x, 2 * w (‖x‖^2) * f x) ≤ 0) (r : ℝ) (hr : 0 < r) : angular f r ≤ 0 := by
  let b := r^2+1
  let w := fun t : ℝ => max (b-t) 0 * max (angular f (Real.sqrt t)) 0
  have ac := angular_continuous c
  have wc : Continuous w := by unfold w; fun_prop
  have hw : 0 ≤ w := fun t => mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hb (t : ℝ) (ht : b ≤ t) : w t = 0 := by
    simp [w,max_eq_right (sub_nonpos.mpr ht)]
  let g := fun x : X => 2 * w (‖x‖^2) * f x
  have gi : Integrable g :=
    compact_radial (by unfold g; fun_prop) b (fun x hx => by simp [g,hb _ hx])
  have a : (∫ x : X, angular g ‖x‖) ≤ 0 := by
    rw [polar_average gi]
    exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (h w b wc hb hw)
  have eq (x : X) : angular g ‖x‖ = 2 * w (‖x‖^2) * angular f ‖x‖ := by
    unfold angular g
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    simp [norm_smul]
  simp_rw [eq] at a
  let m := fun x : X => 2 * w (‖x‖^2) * angular f ‖x‖
  have mc : Continuous m := by unfold m; fun_prop
  have mi : Integrable m :=
    compact_radial mc b (fun x hx => by simp [m,hb _ hx])
  have mp : 0 ≤ m := by
    intro x
    rcases le_total 0 (angular f ‖x‖) with p|p
    · exact mul_nonneg (mul_nonneg (by norm_num) (hw _)) p
    simp [m,w,max_eq_right p]
  by_contra! p
  obtain ⟨x,hx⟩ := exists_norm_eq X hr.le
  have ne : m x ≠ 0 := by
    simp [m,w,hx,max_eq_left p.le,b,p.ne']
  exact a.not_gt (integral_pos_of_integrable_nonneg_nonzero mc mi mp ne)

theorem flux_nonpos [Nontrivial X] {G : X → X} (d : ContDiff ℝ 1 G)
    (tr : ∀ x, LinearMap.trace ℝ X (fderiv ℝ G x).toLinearMap ≤ 0)
    (r : ℝ) (hr : 0 < r) : angular (fun x => ⟪x,G x⟫_ℝ) r ≤ 0 :=
  radial_sign (continuous_id'.inner d.continuous)
    (fun _ _ c hb hw => radial_test c hb hw d tr) r hr

assert_kernel_only radial_sign
assert_kernel_only flux_nonpos



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
