import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityModel

/-! # Linear growth and completeness with arbitrary signed lower moments -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {j k : ℕ} {x z : X} {M : Fin n → ι → ℝ}

theorem term_growth (J : ι → X →L[ℝ] Y) (k : Fin n) (c : ι → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖clip n x • term J k.val c x‖ ≤ C * ‖x‖ := by
  have ct : Continuous (term J k.val c) :=
    (term_smooth J k.val).continuous.comp (continuous_const.prodMk continuous_id')
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:X) 1).exists_bound_of_continuousOn ct.continuousOn
  refine ⟨|B|,abs_nonneg _,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx,term]
  have hn := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn.ne']
  have hb := (hB u (by rw [Metric.mem_closedBall,dist_zero_right,hu])).trans (le_abs_self B)
  have he := term_smul J k.val c ‖x‖ u
  rw [show ‖x‖ • u = x from smul_inv_smul₀ hn.ne' x] at he
  have hs : (‖x‖^2)^(k.val+1) ≤ 1+(‖x‖^2)^(n+1) := by
    rcases le_total (‖x‖^2) 1 with h|h
    · exact (pow_le_one₀ (by positivity) h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h (by omega : k.val+1 ≤ n+1)).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [he,clip,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),
    pow_succ ‖x‖ (2*(k.val+1)),pow_mul]
  calc
    _ ≤ ((1+(‖x‖^2)^(n+1)) * ‖x‖) * |B| :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs hn.le) hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem complete (P : X →L[ℝ] X) (J : ι → X →L[ℝ] Y) (n : ℕ) (M : Fin n → ι → ℝ) :
    Complete (aux P J n M) := by
  choose C hn hb using fun k => term_growth J k (M k)
  apply linear_growth ((fixed_parameter (aux_smooth P J n) M).of_le (by simp))
    (K := ‖P‖ + ∑ k, C k) (b := 0) (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => hn i))
  intro x
  rw [aux,Finset.smul_sum,add_zero,add_mul,Finset.sum_mul]
  exact (norm_add_le _ _).trans (add_le_add (P.le_opNorm x)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i x)))

assert_kernel_only term_growth
assert_kernel_only complete
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
