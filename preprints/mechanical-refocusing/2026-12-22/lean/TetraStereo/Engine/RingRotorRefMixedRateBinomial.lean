import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateCoefficient

/-! # Extraction of a single mixed coefficient from integrated powers -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate

open Set Filter Asymptotics Endpoint Refocus Modal Stability
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

theorem polynomial (f : ℝ → ℝ) (c : ℕ → ℝ) (n l : ℕ) (hl : l ≤ n)
    (eq : ∀ s, f s = ∑ i ∈ Finset.range (n+1), s^i * c i) : extract l f = c l := by
  have ct (i : ℕ) (_ : i ∈ Finset.range (n+1)) :
      ContDiffAt ℝ l (fun s : ℝ => s^i * c i) 0 := by fun_prop
  rw [extract,funext eq,iteratedDeriv_fun_sum ct]
  simp only [iteratedDeriv_mul_const_field,iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr (by omega))]
  · rw [if_pos rfl,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  · intro i _ ne
    rw [if_neg (Ne.symm ne),Nat.cast_zero,zero_mul]

variable {W : ℝ → ℝ} {u v : ι → ℝ → ℝ} {b : ι → ℝ} {l : ℕ}

theorem binomial_integral (cw : Continuous W) (cu : ∀ i, Continuous (u i))
    (cv : ∀ i, Continuous (v i)) (b : ι → ℝ) (hl : l ≤ n) (h : ℝ) :
    extract l (fun s => ∫ t in (0:ℝ)..h, W t * ∑ i, b i * (u i t + s * v i t)^n) =
      (n.choose l : ℝ) * ∫ t in (0:ℝ)..h, W t * ∑ i, b i * (v i t)^l * (u i t)^(n-l) := by
  let g := fun j : ℕ => fun t =>
    W t * ∑ i, b i * (v i t)^j * (u i t)^(n-j)
  have cg (j : ℕ) : Continuous (g j) := by unfold g; fun_prop
  let r := fun j => (n.choose j : ℝ) * ∫ t in (0:ℝ)..h, g j t
  refine polynomial _ r _ l hl ?_
  intro s
  have eq (t : ℝ) : W t * (∑ i, b i * (u i t + s * v i t)^n) =
      ∑ j ∈ Finset.range (n+1), s^j * ((n.choose j : ℝ) * g j t) := by
    simp only [add_comm (u _ t),add_pow,Finset.mul_sum,g]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_finset_sum
    (f := fun j t => s^j * ((n.choose j : ℝ) * g j t)) (fun j _ =>
      (continuous_const.mul (continuous_const.mul (cg j))).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul,r]

assert_kernel_only polynomial
assert_kernel_only binomial_integral
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
