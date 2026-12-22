import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportCoercive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # A fixed-end inequality by nonsingular completion of squares -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

open Real
variable {τ ν : ℝ} {q p : ℝ → X}

/-- For frequencies below π/τ the centered Riccati solution has no pole. -/
theorem below (ht : 0 < τ) (hn : 0 < ν) (hs : ν*τ < π)
    (d : ∀ t, HasDerivAt q (p t) t) (cp : Continuous p)
    (q0 : q 0 = 0) (q1 : q τ = 0) :
    ν^2 * (∫ t in (0:ℝ)..τ, ‖q t‖^2) ≤ ∫ t in (0:ℝ)..τ, ‖p t‖^2 := by
  let a := fun t : ℝ => ν * (t - τ/2)
  let r := fun t : ℝ => -ν * tan (a t)
  have dr (t) (h : t ∈ Icc 0 τ) : HasDerivAt r (-(ν^2) - r t ^ 2) t := by
    have u : a t ∈ Ioo (-(π/2)) (π/2) := by
      unfold a
      constructor <;> nlinarith [h.1,h.2]
    have da : HasDerivAt a ν t := by
      simpa [a] using ((hasDerivAt_id' t).sub_const (τ/2)).const_mul ν
    have g := ((hasDerivAt_tan_of_mem_Ioo u).comp t da).const_mul (-ν)
    convert g using 1
    unfold r
    rw [one_div,← inv_one_add_tan_sq (cos_pos_of_mem_Ioo u).ne', inv_inv]
    ring
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  let b := fun t => r t * ⟪q t,q t⟫_ℝ
  let l := fun t => (-(ν^2)-r t^2)*⟪q t,q t⟫_ℝ +
    r t * (⟪q t,p t⟫_ℝ + ⟪p t,q t⟫_ℝ)
  have db (t) (h : t ∈ Icc 0 τ) : HasDerivAt b (l t) t :=
    (dr t h).mul ((d t).inner ℝ (d t))
  let g := fun t => ‖p t‖^2 - ν^2 * ‖q t‖^2
  have cg : Continuous g := (cp.norm.pow _).sub (continuous_const.mul (cq.norm.pow _))
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.le
    (show ContinuousOn b (Icc 0 τ) from fun t h => (db t h).continuousAt.continuousWithinAt)
    (fun t h => (db t (Ioo_subset_Icc_self h)).hasDerivWithinAt)
    (cg.integrableOn_Icc (μ := volume)) (by
      intro t _
      have k := sq_nonneg ‖p t - r t • q t‖
      rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
        real_inner_smul_right] at k
      unfold g l
      rw [real_inner_self_eq_norm_sq,real_inner_comm (p t) (q t)]
      linarith)
  simp only [b,q1,q0,inner_zero_left,mul_zero,sub_zero,g] at h
  rw [intervalIntegral.integral_sub _ _,intervalIntegral.integral_const_mul] at h
  · exact sub_nonneg.mp h
  · exact (cp.norm.pow _).intervalIntegrable _ _
  · exact (continuous_const.mul (cq.norm.pow _)).intervalIntegrable _ _

theorem fixed_end (ht : 0 < τ) (hn : 0 < ν) (hs : ν*τ = π)
    (d : ∀ t, HasDerivAt q (p t) t) (cp : Continuous p)
    (q0 : q 0 = 0) (q1 : q τ = 0) :
    ν^2 * (∫ t in (0:ℝ)..τ, ‖q t‖^2) ≤ ∫ t in (0:ℝ)..τ, ‖p t‖^2 := by
  have k : Tendsto (fun x : ℝ => x) (𝓝[<] ν) (𝓝 ν) := nhdsWithin_le_nhds
  refine le_of_tendsto ((k.pow 2).mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin, k.eventually (lt_mem_nhds hn)]
    with a ha hp
  exact below ht hp ((mul_lt_mul_of_pos_right ha ht).trans_eq hs) d cp q0 q1

assert_kernel_only below
assert_kernel_only fixed_end

end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
