import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeRay
import TetraStereo.Engine.RingRotorRefRoutePeriodExact

/-! # An upper curvature threshold forces the first antipodal frequency -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F : X → X} {V : X → ℝ} {τ ν : ℝ}

open Real

omit [FiniteDimensional ℝ X] in
theorem symmetric_at_zero (hf : ContDiff ℝ 1 F) (hw : Work F V) :
    (fderiv ℝ F 0).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪fderiv ℝ F 0 x,y⟫_ℝ = ⟪x,fderiv ℝ F 0 y⟫_ℝ
  rw [Census.symmetric hw hf,real_inner_comm x]

theorem spectral_grid (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    {x : X} {a : ℝ} (hx : x ≠ 0) (e : fderiv ℝ F 0 x = a • x) :
    ∃ n : ℕ, Odd n ∧ a = -((n:ℝ)*(π/τ))^2 := by
  have h := quadratic_bound hc hf hw v0 he ht x
  unfold quadratic at h
  rw [e,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  have hneg : 0 < -a := by
    by_contra! hat
    have : 0 < 4 * ‖x‖^2 := by positivity
    exact (not_le.mpr this) (h.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (neg_nonpos.mp hat) (sq_nonneg _))) (by norm_num))))
  have hz := Period.odd_force hc hf he 0
  rw [neg_zero] at hz
  haveI : IsAddTorsionFree X := .of_isTorsionFree ℝ _
  have f0 : F 0 = 0 := neg_eq_self.mp hz.symm
  obtain ⟨n,hn,eq⟩ := Period.quantized hc hf f0 he ht (sqrt_pos.mpr hneg) hx (by
    intro y
    rw [real_inner_comm (fderiv ℝ F 0 y),Census.symmetric hw hf 0 y x,
      e,real_inner_smul_left,sq_sqrt hneg.le,neg_neg])
  refine ⟨n,hn,?_⟩
  rw [← mul_div_assoc,← eq,mul_div_cancel_right₀ _ ht.ne',sq_sqrt hneg.le,neg_neg]

theorem curvature (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (upper : ∀ x : X, x ≠ 0 → -⟪fderiv ℝ F 0 x,x⟫_ℝ < 9*(π/τ)^2 * ‖x‖^2) :
    ∀ x, fderiv ℝ F 0 x = (-((π/τ)^2)) • x := by
  let sy := symmetric_at_zero hf hw
  let B := sy.eigenvectorBasis (show Module.finrank ℝ X = Module.finrank ℝ X from rfl)
  have mode (i : Fin (Module.finrank ℝ X)) : fderiv ℝ F 0 (B i) = (-((π/τ)^2)) • B i := by
    have e : fderiv ℝ F 0 (B i) = sy.eigenvalues rfl i • B i := sy.apply_eigenvectorBasis rfl i
    obtain ⟨n,⟨k,hk⟩,eq⟩ := spectral_grid hc hf hw v0 he ht (B.orthonormal.ne_zero i) e
    have u := upper (B i) (B.orthonormal.ne_zero i)
    rw [e,eq,real_inner_smul_left,real_inner_self_eq_norm_sq,B.orthonormal.1,
      mul_pow] at u
    have c : n = 1 := by
      by_contra h
      have q : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      have r := mul_le_mul_of_nonneg_right (show (9:ℝ) ≤ (n:ℝ)^2 by nlinarith) (sq_nonneg (π/τ))
      linarith only [r,u]
    rw [e,eq,c,Nat.cast_one,one_mul]
  intro x
  rw [← B.sum_repr' x,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,mode,smul_comm]

assert_kernel_only symmetric_at_zero
assert_kernel_only spectral_grid
assert_kernel_only curvature

end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
