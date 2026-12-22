import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeGlobal

/-!
# Convergence along each complete trajectory
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Shear

open Set Filter
open scoped Topology


open Metric Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H G : X → X} {f : ℝ → X} {h t R A B : ℝ} {K : NNReal}


theorem converges [FiniteDimensional ℝ X] (hh : ContDiff ℝ 1 H) (hg : Continuous G)
    (d : ∀ t, HasDerivAt f (H (f t)) t) :
    Tendsto (fun n : ℕ => (step H G (1/n))^[n] (f 0)) atTop (𝓝 (f 1)) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  obtain ⟨R,hr⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    cf.continuousOn
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1)
    (hh.continuous.comp cf).continuousOn
  obtain ⟨K,hk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:X) (R+1)) hh.locallyLipschitz.locallyLipschitzOn
  obtain ⟨D,hg'⟩ := (isCompact_closedBall (0:X) (R+1)).exists_bound_of_continuousOn
    hg.continuousOn
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0 (left_mem_Icc.mpr zero_le_one))
  have hR : 0 ≤ R := (norm_nonneg _).trans (hr 0 (left_mem_Icc.mpr zero_le_one))
  have hD : 0 ≤ D := (norm_nonneg _).trans (hg' 0 (mem_closedBall_self (by positivity)))
  have h0 : Tendsto (fun n : ℕ => (K*B+D)*(1/n)*exp K) atTop (𝓝 0) := by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      ((K:ℝ)*B+D)).mul_const (exp K)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ),h0.eventually (gt_mem_nhds hε),
    h0.eventually (gt_mem_nhds zero_lt_one)] with n hn hp h₁
  have ht : (n:ℝ)*(1/n) = 1 := by
    have h : (n:ℝ) ≠ 0 := by positivity
    field_simp
  have he := iterate_bound d hb hk hr hg' (by positivity)
    (by positivity : 0 ≤ (1:ℝ)/n) (le_of_lt h₁) n ht.le
  rw [ht,mul_one,mul_one] at he
  rw [dist_comm,dist_eq_norm]
  exact he.trans_lt hp


assert_kernel_only converges

end TetraStereo.Engine.RingSaddle.Passage.Shear
end
