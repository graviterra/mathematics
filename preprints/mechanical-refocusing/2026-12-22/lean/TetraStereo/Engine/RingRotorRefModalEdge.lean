import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAnnihilate

/-! # Cayley–Hamilton at a vanishing new stiffness -/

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

open Matrix Polynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {u : Fin n → σ → ℝ} {w : Fin n → ℝ}
    {M : Matrix σ σ ℝ} {U : Matrix σ (Fin n) ℝ} {V : Matrix (Fin n) σ ℝ}
    {x : σ → ℝ}

omit [Fintype σ] [DecidableEq σ] in
theorem old_stiffness (u : Fin n → σ → ℝ) (w : Fin n → ℝ) :
    stiffness u w = (Matrix.of u)ᵀ * (diagonal w * Matrix.of u) := by
  ext i j
  rw [Matrix.mul_apply,stiffness,of_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [diagonal_mul,of_apply,transpose_apply]
  ring

omit [DecidableEq σ] in
theorem independent_gram (hu : LinearIndependent ℝ u) :
    (Matrix.of u * (Matrix.of u)ᵀ).det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [← mulVec_mulVec,mulVec_transpose] at he
  have hz : v ᵥ* Matrix.of u = 0 := by
    rw [← dotProduct_self_eq_zero,← dotProduct_mulVec,he,dotProduct_zero]
  rw [vecMul_eq_sum] at hz
  exact hv (funext ((Fintype.linearIndependent_iff.mp hu) v hz))

theorem column_isolation (hu : LinearIndependent ℝ u) (hw : ∀ i, 0 < w i)
    (hx : ∀ c : Fin n → ℝ, ∑ i, c i • u i ≠ x) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ (∀ i, aeval (stiffness u w) p *ᵥ u i = 0) ∧
      x ⬝ᵥ aeval (stiffness u w) p *ᵥ x ≠ 0 := by
  let U := (Matrix.of u)ᵀ
  let V := diagonal w * Matrix.of u
  have hdet : (V*U).det ≠ 0 := by
    unfold U V
    rw [Matrix.mul_assoc,det_mul,det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hw i).ne')
      (independent_gram hu)
  have he : ∀ x, V *ᵥ x = 0 → Uᵀ *ᵥ x = 0 := by
    intro x hv
    unfold V at hv
    rw [← mulVec_mulVec] at hv
    unfold U
    rw [transpose_transpose]
    funext i
    have hz := congrFun hv i
    rw [mulVec_diagonal] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hw i).ne'
  have hy (c : Fin n → ℝ) : U *ᵥ c ≠ x := by
    rw [show U = (Matrix.of u)ᵀ from rfl,mulVec_transpose,vecMul_eq_sum]
    exact hx c
  rw [old_stiffness]
  refine ⟨(V*U).charpoly,by simp,?_,isolate hdet he hy⟩
  intro i
  have hh := annihilate U V (Pi.single i 1)
  rw [mulVec_single_one] at hh
  exact hh

theorem polynomial_vanish {d : ι → σ → ℝ} (c : ι → ℝ)
    (h : ∀ p : Fin (n+1), ∑ i, c i * (d i ⬝ᵥ (M ^ (p : ℕ)) *ᵥ d i) = 0)
    (q : ℝ[X]) (hq : q.natDegree ≤ n) :
    ∑ i, c i * (d i ⬝ᵥ aeval M q *ᵥ d i) = 0 := by
  rw [aeval_eq_sum_range' (show q.natDegree < n+1 by omega)]
  simp only [sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p hp => ?_
  have he := congrArg (q.coeff p * ·) (h ⟨p,Finset.mem_range.mp hp⟩)
  simp only [Finset.mul_sum,mul_zero] at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  ring

assert_kernel_only old_stiffness
assert_kernel_only independent_gram
assert_kernel_only column_isolation
assert_kernel_only polynomial_vanish
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
