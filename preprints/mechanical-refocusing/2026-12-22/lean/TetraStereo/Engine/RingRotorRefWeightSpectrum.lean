import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWeightLocal
import TetraStereo.Engine.RingRotorRefModalCompress

/-! # Hermitian spectrum of a positive spring system -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Matrix
open scoped Topology

variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {n k : ℕ} {u : ι → σ → ℝ} {w : ι → ℝ} {a : Fin n → ι}

open Unitary

theorem trace_pow_hermitian {M : Matrix σ σ ℝ} (h : M.IsHermitian) (p : ℕ) :
    Matrix.trace (M ^ p) = ∑ i, h.eigenvalues i ^ p := by
  conv_lhs => rw [h.spectral_theorem,← map_pow,conjStarAlgAut_apply,trace_mul_comm,
    ← Matrix.mul_assoc]
  simp [diagonal_pow]

def spectrumOf (u : ι → σ → ℝ) (w : ι → ℝ) : σ → ℝ :=
  (stiffness_selfadjoint u w).eigenvalues

omit [DecidableEq σ] in
theorem energy_nonnegative (hw : ∀ i, 0 < w i) (x : σ → ℝ) :
    0 ≤ x ⬝ᵥ stiffness u w *ᵥ x := by
  rw [stiffness_apply,dotProduct_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [dotProduct_smul,dotProduct_comm x,smul_eq_mul,mul_assoc,← sq]
  exact mul_nonneg (hw i).le (sq_nonneg _)

theorem spectrumOf_nonnegative (hw : ∀ i, 0 < w i) (i : σ) : 0 ≤ spectrumOf u w i := by
  rw [spectrumOf,Matrix.IsHermitian.eigenvalues_eq,star_trivial]
  exact energy_nonnegative hw _

/-- The free translation gives a common root of the characteristic polynomials. -/
theorem spectrumOf_zero {x : σ → ℝ} (hx : x ≠ 0) (ht : ∀ e, u e ⬝ᵥ x = 0)
    (w : ι → ℝ) : ∃ i, spectrumOf u w i = 0 := by
  have hv : stiffness u w *ᵥ x = 0 := by simp [stiffness_apply,ht]
  have e := Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,hx,hv⟩
  rw [(stiffness_selfadjoint u w).det_eq_prod_eigenvalues,Finset.prod_eq_zero_iff] at e
  obtain ⟨i,_,hi⟩ := e
  exact ⟨i,hi⟩

def spectralData (n : ℕ) (v : σ → ℝ) (p : Fin n) :=
  (∑ i, v i ^ (p.val+1)) / ((p.val+1:ℕ) : ℝ)

omit [DecidableEq σ] in
theorem spectralData_continuous : Continuous (spectralData (σ:=σ) n) :=
  continuous_pi fun _ => (continuous_finset_sum _ (fun i _ =>
    (continuous_apply i).pow _)).div_const _

theorem traceData_eq (n : ℕ) (u : ι → σ → ℝ) (w : ι → ℝ) :
    traceData n u w = spectralData n (spectrumOf u w) := by
  funext p
  rw [traceData,powerSum,trace_pow_hermitian (stiffness_selfadjoint _ _)]
  rfl

assert_kernel_only trace_pow_hermitian
assert_kernel_only energy_nonnegative
assert_kernel_only spectrumOf_nonnegative
assert_kernel_only spectrumOf_zero
assert_kernel_only spectralData_continuous
assert_kernel_only traceData_eq
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
