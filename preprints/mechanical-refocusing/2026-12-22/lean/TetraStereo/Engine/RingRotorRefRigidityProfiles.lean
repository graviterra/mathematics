import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRigidityBonds

/-! # A single marked edge with any prescribed first moment discrepancy -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Physical

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

open Endpoint Refocus Transport Modal

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {h : ℝ} {r n : ℕ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {u : ι → σ → ℝ} {w : ι → ℝ}
    {D : (σ → ℝ) →ₗ[ℝ] X} {y : ι → Y}

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem realize (J : ι → X →L[ℝ] Y) (hw : ∀ i, 0 < w i)
    (a : ι → Atoms 2) (p : ∀ i t, t ∈ (a i).s → 0 < t)
    (mass : ∀ i, (a i).mass = 1) :
    ∃ e : ι → ℝ → Bond X Y, Valid J (fun i => (a i).s) e ∧
      effective 0 (fun i => (a i).s) e = w ∧
      (∀ i t, t ∈ (a i).s → (e i t).rest < (e i t).a) ∧
      ∀ i j, mom (fun i => (a i).s) e i j = (a i).val (fun t => t^j) := by
  let e := fun i => spring (J i) (w i) (hw i) (a i)
  have k (i t) (ht : t ∈ (a i).s) := spring_parameters (J i) (w i) (hw i) (a i) t ht
  refine ⟨e,?_,?_,fun i t ht => (k i t ht).2.2,?_⟩
  · intro i t ht
    refine ⟨rfl,?_⟩
    have h := p i t ht
    simp [e,spring,Stability.Realization.radius,h,inv_pow,Real.sq_sqrt h.le]
  · funext i
    rw [effective,Pi.zero_apply,zero_add]
    have m := mass i
    simp only [Atoms.mass,Atoms.val,mul_one] at m
    exact (Finset.sum_congr rfl fun t ht => (k i t ht).2.1).trans
      (by rw [← Finset.sum_mul,m,one_mul])
  · intro i j
    exact Finset.sum_congr rfl fun t ht => congrArg (· * t^j) (k i t ht).1

/-- The number d is one less than the first differing moment index.
All other edges are held fixed. -/
structure Pair (J : ι → X →L[ℝ] Y) (w : ι → ℝ) (a : ι) (d : ℕ) where
  I : ι → Finset ℝ
  K : ι → Finset ℝ
  e : ι → ℝ → Bond X Y
  f : ι → ℝ → Bond X Y
  left : Valid J I e
  right : Valid J K f
  wl : effective 0 I e = w
  wr : effective 0 K f = w
  cap : ∀ i, (I i).card ≤ (d+2)/2 ∧ (K i).card ≤ (d+3)/2
  shorter : ∀ i, (∀ u ∈ I i, (e i u).rest < (e i u).a) ∧
    (∀ u ∈ K i, (f i u).rest < (f i u).a)
  fixed : ∀ i, i ≠ a → I i = K i ∧ ∀ j, mom I e i j = mom K f i j
  low : ∀ i j, j < d+1 → mom I e i j = mom K f i j
  high : mom I e a (d+1) < mom K f a (d+1)

assert_kernel_only realize
assert_kernel_only Pair

end TetraStereo.Engine.RingSaddle.Passage.Multi.Physical
end
