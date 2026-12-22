import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow
import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalSpanning

/-! # The differential of the trace chart -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Matrix
open scoped Topology

variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {n k : ℕ} {u : ι → σ → ℝ} {w : ι → ℝ} {a : Fin n → ι}

open scoped Matrix.Norms.Operator

/-- Normalized power sums avoid choosing eigenvector branches. -/
def powerSum (M : Matrix σ σ ℝ) (p : ℕ) : ℝ :=
  trace (M ^ (p+1)) / ((p+1 : ℕ) : ℝ)

theorem powerSum_diff (p : ℕ) : ContDiff ℝ 1 (fun M : Matrix σ σ ℝ => powerSum M p) :=
  ((traceLinearMap σ ℝ ℝ).toContinuousLinearMap.contDiff.comp
    (contDiff_id.pow (p+1))).div_const _

theorem powerSum_deriv (M D : Matrix σ σ ℝ) (p : ℕ) :
    HasDerivAt (fun t : ℝ => powerSum (M + t • D) p) (trace (M^p * D)) 0 := by
  have d : HasDerivAt (fun t : ℝ => M + t • D) D 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const D).const_add M)
  have h := ((traceLinearMap σ ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    0 (d.fun_pow' (p+1))).div_const ((p+1:ℕ):ℝ)
  change HasDerivAt (fun t : ℝ => powerSum (M + t • D) p)
    (trace (∑ i ∈ Finset.range (p+1), (M + (0:ℝ) • D)^(p-i) * D *
      (M + (0:ℝ) • D)^i) / _) 0 at h
  have eq (i : ℕ) (hi : i ∈ Finset.range (p+1)) :
      trace (M^(p-i) * D * M^i) = trace (M^p * D) := by
    rw [trace_mul_cycle, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi))]
  rw [zero_smul,add_zero,trace_sum,Finset.sum_congr rfl eq,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)] at h
  exact h

/-- Stiffness is linear in the actual spring weights. -/
def weightOp (u : ι → σ → ℝ) : (ι → ℝ) →L[ℝ] Matrix σ σ ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := stiffness u
      map_add' := by intros; ext; simp [stiffness,add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [stiffness,mul_assoc,Finset.mul_sum] }

omit [DecidableEq σ] in
theorem trace_weight (M : Matrix σ σ ℝ) (u : ι → σ → ℝ) (w : ι → ℝ) :
    trace (M * stiffness u w) = ∑ e, (u e ⬝ᵥ M *ᵥ u e) * w e := by
  simp only [trace,diag_apply,mul_apply,stiffness,of_apply,Finset.mul_sum]
  simp_rw [show ∀ i, (∑ j, ∑ e, M i j * (w e * u e j * u e i)) =
      ∑ e, ∑ j, M i j * (w e * u e j * u e i) from fun i => Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [dotProduct,mulVec,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

assert_kernel_only powerSum_diff
assert_kernel_only powerSum_deriv
assert_kernel_only trace_weight
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
