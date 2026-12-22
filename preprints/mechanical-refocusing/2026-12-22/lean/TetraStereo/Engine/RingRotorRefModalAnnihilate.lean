import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalPolynomial

/-! # A polynomial separating the next independent incidence column -/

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

theorem interlace (U : Matrix σ (Fin n) ℝ) (V : Matrix (Fin n) σ ℝ) (p : ℝ[X]) :
    aeval (U*V) p * U = U * aeval (V*U) p := by
  have pow (k : ℕ) : (U*V)^k * U = U * (V*U)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Matrix.mul_assoc,ih,pow_succ']
      simp only [Matrix.mul_assoc]
  rw [aeval_eq_sum_range,aeval_eq_sum_range,Matrix.sum_mul,Matrix.mul_sum]
  simp only [Matrix.smul_mul,Matrix.mul_smul,pow]

theorem annihilate (U : Matrix σ (Fin n) ℝ) (V : Matrix (Fin n) σ ℝ) (c : Fin n → ℝ) :
    aeval (U*V) (V*U).charpoly *ᵥ (U *ᵥ c) = 0 := by
  rw [mulVec_mulVec,interlace,aeval_self_charpoly,Matrix.mul_zero,Matrix.zero_mulVec]

theorem on_kernel (hz : M *ᵥ x = 0) (p : ℝ[X]) : aeval M p *ᵥ x = p.coeff 0 • x := by
  rw [aeval_eq_sum_range,sum_mulVec,Finset.sum_eq_single 0]
  · simp [smul_mulVec]
  · intro k _ hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [smul_mulVec,pow_succ,← mulVec_mulVec,hz,mulVec_zero,smul_zero]
  · intro h
    simp at h

theorem isolate (hg : (V*U).det ≠ 0) (he : ∀ x, V *ᵥ x = 0 → Uᵀ *ᵥ x = 0)
    (hx : ∀ y, U *ᵥ y ≠ x) :
    x ⬝ᵥ aeval (U*V) (V*U).charpoly *ᵥ x ≠ 0 := by
  have h₀ : (V*U).charpoly.coeff 0 ≠ 0 := by
    rw [det_eq_sign_charpoly_coeff] at hg
    exact right_ne_zero_of_mul hg
  have sur : Function.Surjective ((V*U).mulVec) :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hg))
  obtain ⟨c,hc⟩ := sur (V *ᵥ x)
  let r := x - U *ᵥ c
  have hv : V *ᵥ r = 0 := by
    dsimp [r]
    rw [mulVec_sub,mulVec_mulVec,hc,sub_self]
  have hr : (U*V) *ᵥ r = 0 := by rw [← mulVec_mulVec,hv,mulVec_zero]
  have hu := he r hv
  rw [mulVec_transpose] at hu
  have hq : r ⬝ᵥ x = r ⬝ᵥ r := by
    have eq : r ⬝ᵥ (x-U *ᵥ c) = r ⬝ᵥ x := by
      rw [dotProduct_sub,dotProduct_mulVec,hu,zero_dotProduct,sub_zero]
    exact eq.symm
  have hne : r ≠ 0 := sub_ne_zero.mpr (hx c).symm
  have ha : aeval (U*V) (V*U).charpoly *ᵥ x = (V*U).charpoly.coeff 0 • r := by
    rw [← on_kernel hr]
    dsimp [r]
    rw [mulVec_sub,annihilate,sub_zero]
  rw [ha,dotProduct_smul,dotProduct_comm,hq,smul_eq_mul]
  exact mul_ne_zero h₀ (mt dotProduct_self_eq_zero.mp hne)

assert_kernel_only interlace
assert_kernel_only annihilate
assert_kernel_only on_kernel
assert_kernel_only isolate
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
