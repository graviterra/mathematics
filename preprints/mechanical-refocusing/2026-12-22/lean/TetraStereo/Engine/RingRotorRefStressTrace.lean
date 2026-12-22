import TetraStereo.KernelOnly
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A finite spectral search bound for bipartite rivals -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.StressTrace

open Matrix

variable {V Y : Type} [Fintype V] [Fintype Y]

/-- The anticommutator with the bipartition sign cancels all off-diagonal
entries. Pair it with two null vectors of a scalar compression. -/
theorem cancellation (H : V → V → ℝ) (s θ y : V → ℝ)
    (hs : ∀ i j, i ≠ j → (s i + s j)*H i j = 0)
    (hl : ∀ i, ∑ j, H i j*y j = 0) (hr : ∀ j, ∑ i, θ i * H i j = 0) :
    ∑ i, (θ i*s i*y i) * H i i = 0 := by
  classical
  have a : ∑ i, ∑ j, θ i * s i * (H i j * y j) = 0 := by
    simp only [← Finset.mul_sum,hl,mul_zero,Finset.sum_const_zero]
  have b : ∑ i, ∑ j, (θ i * H i j) * (s j*y j) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hr,zero_mul,Finset.sum_const_zero]
  have e := congrArg₂ (· + ·) a b
  simp only [← Finset.sum_add_distrib,add_zero] at e
  apply (mul_eq_zero.mp (show (2:ℝ)*(∑ i, (θ i*s i*y i)*H i i) = 0 from ?_)).resolve_left
    (by norm_num)
  rw [Finset.mul_sum,← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · ring
  · intro j _ hj
    linear_combination θ i * y j * hs i j hj.symm

variable [DecidableEq V] [DecidableEq Y]

/-- A single scalar bound for all spatial eigenvalues, even with
anisotropic couplings. Only the diagonal compressions need be checked. -/
theorem cutoff (K B : Matrix (V × Y) (V × Y) ℝ) (s θ y : V → ℝ)
    (a : ℝ) (ha : 0 < a) (hw : ∀ i, a ≤ θ i*s i*y i)
    (hp : B.PosSemidef)
    (hs : ∀ k i j, i ≠ j → (s i+s j)*(B (i,k) (j,k)-K (i,k) (j,k)) = 0)
    (hl : ∀ k i, ∑ j, (B (i,k) (j,k)-K (i,k) (j,k))*y j = 0)
    (hr : ∀ k j, ∑ i, θ i*(B (i,k) (j,k)-K (i,k) (j,k)) = 0)
    (t : V × Y) :
    hp.1.eigenvalues t ≤ (∑ v : V × Y, (θ v.1*s v.1*y v.1)*K v v) / a := by
  have eq : ∑ v : V × Y, (θ v.1*s v.1*y v.1)*B v v =
      ∑ v : V × Y, (θ v.1*s v.1*y v.1)*K v v := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    simp only [← mul_sub]
    exact cancellation (fun i j => B (i,k) (j,k)-K (i,k) (j,k)) s θ y (hs k) (hl k) (hr k)
  have e : hp.1.eigenvalues t ≤ B.trace := by
    rw [hp.1.trace_eq_sum_eigenvalues]
    simpa using Finset.single_le_sum (f := hp.1.eigenvalues) (fun i _ => hp.eigenvalues_nonneg i)
      (Finset.mem_univ t)
  rw [le_div_iff₀ ha,mul_comm,← eq]
  apply (mul_le_mul_of_nonneg_left e ha.le).trans
  rw [Matrix.trace,Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hw _) hp.diag_nonneg

assert_kernel_only cancellation
assert_kernel_only cutoff
end TetraStereo.Engine.RingSaddle.Passage.StressTrace
end
