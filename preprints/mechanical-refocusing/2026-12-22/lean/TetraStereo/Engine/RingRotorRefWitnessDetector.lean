import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessGeneric

/-! # A finite polynomial extracting the kernel component -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Polynomial

omit [Fintype ι] [DecidableEq ι] in
theorem eigen_read {M : Matrix Ω Ω ℝ} (q : ℝ[X]) (x : Ω → ℝ) (r : ℝ)
    (hx : M *ᵥ x = r • x) :
    Polynomial.aeval M q *ᵥ x = q.eval r • x := by
  have pow (n : ℕ) : M ^ n *ᵥ x = r ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,hx,smul_smul,pow_succ]
  rw [aeval_eq_sum_range,← coe_aeval_eq_eval,aeval_eq_sum_range,sum_mulVec,Finset.sum_smul]
  simp only [smul_mulVec,pow,smul_smul,smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem kernel_polynomial {M : Matrix Ω Ω ℝ} (hm : M.IsHermitian) :
    ∃ q : ℝ[X], q.natDegree ≤ Fintype.card Ω ∧ q.eval 0 ≠ 0 ∧
      ∀ x, M *ᵥ (Polynomial.aeval M q *ᵥ x) = 0 := by
  let f (i : Ω) : ℝ[X] := if hm.eigenvalues i = 0 then 1 else X - C (hm.eigenvalues i)
  let q := ∏ i, f i
  refine ⟨q,(natDegree_prod_le _ _).trans ?_,?_,?_⟩
  · have h (i : Ω) (_ : i ∈ Finset.univ) : (f i).natDegree ≤ 1 := by
      unfold f
      split <;> simp
    simpa using Finset.sum_le_sum h
  · unfold q
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    unfold f
    split <;> simp_all
  intro x
  let b := hm.eigenvectorBasis
  have he (i : Ω) : M *ᵥ (Polynomial.aeval M q *ᵥ ⇑(b i)) = 0 := by
    have e := hm.mulVec_eigenvectorBasis i
    rw [eigen_read q _ _ e,mulVec_smul,e]
    by_cases h : hm.eigenvalues i = 0
    · rw [h,zero_smul,smul_zero]
    have z : q.eval (hm.eigenvalues i) = 0 := by
      unfold q
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,h])
    rw [z,zero_smul]
  have hv := congrArg (WithLp.linearEquiv 2 ℝ (Ω → ℝ)) (b.sum_repr' (WithLp.toLp 2 x)).symm
  simp only [map_sum,map_smul] at hv
  change x = ∑ i, _ • ⇑(b i) at hv
  rw [hv]
  simp only [mulVec_sum,mulVec_smul,he,smul_zero,Finset.sum_const_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem residual {M : Matrix Ω Ω ℝ} (q : ℝ[X]) (x : Ω → ℝ) (hx : M *ᵥ x = 0) :
    Polynomial.aeval M q *ᵥ x = q.eval 0 • x :=
  eigen_read q x 0 (by rw [hx,zero_smul])

theorem sym_eval (S : Finset Ω) (w : ι → ℝ) (q : ℝ[X]) (x y : Ω → ℝ) :
    x ⬝ᵥ Polynomial.aeval (B.block S w) q *ᵥ y =
    y ⬝ᵥ Polynomial.aeval (B.block S w) q *ᵥ x := by
  rw [aeval_eq_sum_range]
  simp only [sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [B.power_symm S w i x y]

assert_kernel_only eigen_read
assert_kernel_only kernel_polynomial
assert_kernel_only residual
assert_kernel_only sym_eval
end TetraStereo.Engine.RingSaddle.Passage.Network
end
