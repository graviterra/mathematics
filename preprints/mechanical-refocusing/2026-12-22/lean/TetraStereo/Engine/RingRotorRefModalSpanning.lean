import Mathlib.Algebra.MvPolynomial.Funext
import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalIncidence

/-! # Generic row rank of the stiffness profiles on every spanning family -/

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

variable {κ : Type} {d : Fin n → ι → ℝ} {z x : Fin n → ι → ℝ} {μ : Fin n → ℝ}
    {c : ι → ℝ}
open Matrix
variable {R S : Type} [CommRing R] [CommRing S]
    {σ : Type} [Fintype σ] [DecidableEq σ] {u : ι → σ → ℝ} {w : ι → ℝ}
    {b : Fin n → σ → ℝ}
variable {a : Fin n → ι}

/-- The selected edges can be a spanning tree. -/
def minorCertificate (u : ι → σ → ℝ) (a : Fin n → ι) : MvPolynomial ι ℝ :=
  (Matrix.of fun p i =>
    profiles n (fun e j => MvPolynomial.C (u e j)) MvPolynomial.X p (a i)).det

def selected (u : ι → σ → ℝ) (a : Fin n → ι) (w : ι → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p i => profiles n u w p (a i)

theorem minor_eval (w : ι → ℝ) : MvPolynomial.eval w (minorCertificate u a) =
    (selected u a w).det := by
  rw [minorCertificate,RingHom.map_det,selected]
  have he := map_profiles (MvPolynomial.eval w) n
    (fun e j => MvPolynomial.C (u e j)) MvPolynomial.X
  simp only [MvPolynomial.eval_C,MvPolynomial.eval_X] at he
  rw [← he]
  rfl

def insertWeights [DecidableEq ι] (a : Fin n → ι) (v : Fin n → ℝ) (e : ι) :=
  ∑ i, if e = a i then v i else 0

omit [Fintype σ] [DecidableEq σ] in
theorem stiffness_insert [DecidableEq ι] (u : ι → σ → ℝ) (a : Fin n → ι) (v : Fin n → ℝ) :
    stiffness u (insertWeights a v) = stiffness (u ∘ a) v := by
  ext i j
  simp only [stiffness,insertWeights,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem minor_nonzero (ha : LinearIndependent ℝ (u ∘ a)) : minorCertificate u a ≠ 0 := by
  classical
  obtain ⟨w,_,h⟩ := independent_witness ha
  have ht : selected u a (insertWeights a w) = Matrix.of (profiles n (u ∘ a) w) := by
    ext i j
    simp only [selected,of_apply,profiles,stiffness_insert,Function.comp_apply]
  intro eq
  apply (full_iff _ _).mp h
  rw [← ht,← minor_eval,eq,map_zero]

omit [Fintype ι] in
theorem generic_poly {p : MvPolynomial ι ℝ} (h : p ≠ 0) :
    Dense {w | MvPolynomial.eval w p ≠ 0} := by
  have he : ∃ w, MvPolynomial.eval w p ≠ 0 := by
    by_contra! hs
    exact h (MvPolynomial.funext fun w => (hs w).trans (map_zero _).symm)
  obtain ⟨w,hw⟩ := he
  exact dense_poly hw

theorem selected_generic (ha : LinearIndependent ℝ (u ∘ a)) :
    Dense {w | (selected u a w).det ≠ 0} := by
  simpa only [minor_eval] using generic_poly (minor_nonzero ha)

theorem joint_generic [DecidableEq ι] (ha : LinearIndependent ℝ (u ∘ a))
    (hp : certificate n u ≠ 0) :
    Dense {w | (selected u a w).det ≠ 0 ∧ PairRank (profiles n u w)} := by
  simpa only [map_mul,mul_ne_zero_iff,minor_eval,certified] using
    generic_poly (mul_ne_zero (minor_nonzero ha) hp)

assert_kernel_only minor_eval
assert_kernel_only stiffness_insert
assert_kernel_only minor_nonzero
assert_kernel_only generic_poly
assert_kernel_only selected_generic
assert_kernel_only joint_generic
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
