import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalPolarize

/-! # Changing from modal squares to stiffness powers -/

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

def Vanish (c : ι → ℝ) (x z : Fin n → ι → ℝ) : Prop :=
  ∀ i j, ∑ e, c e * x i e * z j e = 0

def transform (μ : Fin n → ℝ) (z : Fin n → ι → ℝ) (p : Fin n) (e : ι) : ℝ :=
  ∑ j, z j e * μ j ^ (p : ℕ)

def PairRank (z : Fin n → ι → ℝ) : Prop :=
  ∀ c, Vanish c z z → ∀ e, c e = 0

theorem Vanish.swap (h : Vanish c x z) : Vanish c z x := by
  intro j i
  simp_rw [mul_right_comm (c _) (z j _)]
  exact h i j

theorem change_basis (c : ι → ℝ) (x z : Fin n → ι → ℝ) (μ : Fin n → ℝ) (i p : Fin n) :
    (∑ e, c e * x i e * transform μ z p e) =
    ∑ j, (∑ e, c e * x i e * z j e) * μ j ^ (p : ℕ) := by
  simp only [transform,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem Vanish.forward (h : Vanish c x z) (μ : Fin n → ℝ) : Vanish c x (transform μ z) := by
  intro i p
  rw [change_basis]
  simp [h _ _]

theorem Vanish.backward (h : Vanish c x (transform μ z)) (hμ : Function.Injective μ) :
    Vanish c x z := by
  intro i j
  have k := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (v := fun k => ∑ e, c e * x i e * z k e) hμ (fun p => (change_basis _ _ _ _ i p).symm.trans
      (h i p))
  exact congrFun k j

theorem PairRank.modal (r : PairRank (transform μ (fun j i => (d j i)^2))) :
    FourthRank d := by
  intro b h
  have he : Vanish b (fun j i => (d j i)^2) (fun j i => (d j i)^2) := fun i j => h j i
  exact r b (((he.forward μ).swap).forward μ)

theorem FourthRank.polynomial (r : FourthRank d) (hμ : Function.Injective μ) :
    PairRank (transform μ (fun j i => (d j i)^2)) := by
  intro b h
  have he := (((h.backward hμ).swap).backward hμ)
  exact r b (fun i j => he j i)

assert_kernel_only change_basis
assert_kernel_only Vanish.forward
assert_kernel_only Vanish.backward
assert_kernel_only PairRank.modal
assert_kernel_only FourthRank.polynomial
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
