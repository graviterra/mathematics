import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalVandermonde

/-! # A determinantal certificate for the fourth-rank condition -/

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

variable {R S : Type} [CommRing R] [CommRing S] [DecidableEq ι]

def pairMatrix (z : Fin n → ι → R) : Matrix (Fin n × Fin n) ι R :=
  Matrix.of fun p e => z p.1 e * z p.2 e

def gramTest (z : Fin n → ι → R) : R :=
  ((pairMatrix z)ᵀ * pairMatrix z).det

theorem map_gram (f : R →+* S) (z : Fin n → ι → R) :
    f (gramTest z) = gramTest (fun i e => f (z i e)) := by
  rw [gramTest,RingHom.map_det,gramTest]
  congr 1
  ext i j
  simp [pairMatrix,mul_apply]

omit [DecidableEq ι] in
theorem nullspace (z : Fin n → ι → ℝ) (c : ι → ℝ) : Vanish c z z ↔ pairMatrix z *ᵥ c = 0 := by
  have h (i j : Fin n) : (pairMatrix z *ᵥ c) (i,j) = ∑ e, c e * z i e * z j e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [pairMatrix,of_apply]
    ring
  constructor
  · intro a
    funext ⟨i,j⟩
    exact (h i j).trans (a i j)
  · intro a i j
    rw [← h,a]
    rfl

theorem gram_iff (z : Fin n → ι → ℝ) : gramTest z ≠ 0 ↔ PairRank z := by
  constructor
  · intro hn t he
    by_contra hh
    have hh' : t ≠ 0 := fun hz => hh (congrFun hz)
    apply hn
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨t,hh',?_⟩
    rw [← mulVec_mulVec,(nullspace z t).mp he,mulVec_zero]
  intro r h
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [← mulVec_mulVec,mulVec_transpose] at he
  have hz : pairMatrix z *ᵥ v = 0 := by
    rw [← dotProduct_self_eq_zero,dotProduct_mulVec,he,zero_dotProduct]
  exact hv (funext (r v ((nullspace z v).mpr hz)))

assert_kernel_only map_gram
assert_kernel_only nullspace
assert_kernel_only gram_iff
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
