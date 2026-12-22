import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAverageWeight

/-! # Positive time averages on every even multidegree -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

namespace Average
open MvPolynomial Radial
variable {κ : Type} {p : MvPolynomial κ ℝ} {C : κ → ℝ → ℝ}

variable [DecidableEq κ]

theorem Invariant.zero (hi : Invariant p) (hh : 0 < h)
    (hc : ∀ i, Continuous (C i)) (h₀ : ∀ i, C i 0 = 1)
    (hz : ∀ x : κ → ℝ, (∫ t in (0:ℝ)..h, eval (fun i => C i t * x i) p) = 0) :
    p = 0 := by
  let g := fun d : κ →₀ ℕ => fun t => power d (fun i => C i t)
  have cg (d : κ →₀ ℕ) : Continuous (g d) := by unfold g power; fun_prop
  let a := fun d => ∫ t in (0:ℝ)..h, g d t
  have he : weighted p a = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [weight_eval,map_zero]
    have eq (t : ℝ) : eval (fun i => C i t * x i) p =
        ∑ d ∈ p.support, p.coeff d * g d t * power d x := scale_eval p _ _
    have e := hz x
    simp_rw [eq] at e
    rw [intervalIntegral.integral_finset_sum
      (f := fun d t => p.coeff d * g d t * power d x)
      (fun d _ => (Continuous.intervalIntegrable (by fun_prop) _ _))] at e
    simpa only [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,a] using e
  apply MvPolynomial.eq_zero_iff.mpr
  intro d
  by_contra hd
  have hm := MvPolynomial.mem_support_iff.mpr hd
  have hp : 0 < a d := by
    apply intervalIntegral.integral_pos hh (cg d).continuousOn
    · intro t _
      exact Finset.prod_nonneg fun i _ => (hi.even d hm i).pow_nonneg _
    · exact ⟨0,⟨le_rfl,hh.le⟩,by simp [g,power,h₀]⟩
  have hw := weight_coeff p a d hm
  rw [he,coeff_zero] at hw
  exact mul_ne_zero hd hp.ne' hw.symm

assert_kernel_only Invariant.zero
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
