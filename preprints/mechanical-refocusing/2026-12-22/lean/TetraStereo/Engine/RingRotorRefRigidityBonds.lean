import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalPhysical
import TetraStereo.Engine.RingRotorRefStabilityRealize

/-! # Realizing prescribed effective stiffnesses without external springs -/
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

open Stability.Realization
variable {R : ℝ}

def strength (w : ℝ) (a : Atoms R) (t : ℝ) :=
  Stability.Realization.mass a t * (w + radius t ^ 2)

theorem strength_pos (w : ℝ) (hw : 0 < w) (a : Atoms R) (t : ℝ) :
    0 < strength w a t :=
  mul_pos (Stability.Realization.mass_pos a t) (add_pos_of_pos_of_nonneg hw (sq_nonneg _))

def spring (J : X →L[ℝ] Y) (w : ℝ) (hw : 0 < w) (a : Atoms R) (t : ℝ) :
    Bond X Y where
  J := J
  a := radius t
  k := strength w a t
  rest := Stability.Realization.mass a t * radius t ^ 3 / strength w a t
  hk := strength_pos w hw a t
  hr := div_pos (mul_pos (Stability.Realization.mass_pos a t) (pow_pos (radius_pos t) _))
    (strength_pos w hw a t)
  ha := radius_pos _

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem spring_parameters (J : X →L[ℝ] Y) (w : ℝ) (hw : 0 < w) (a : Atoms R)
    (t : ℝ) (ht : t ∈ a.s) :
    let b := spring J w hw a t
    weight b = a.f t ∧ b.k - b.k*b.rest/b.a = a.f t * w ∧ b.rest < b.a := by
  have p := radius_pos t
  have q := strength_pos w hw a t
  have z := a.pos t ht
  simp only [spring,weight,Stability.Realization.mass,if_pos ht]
  refine ⟨by field_simp,?_,?_⟩
  · rw [mul_div_cancel₀ _ q.ne']
    simp only [strength,Stability.Realization.mass,if_pos ht]
    field_simp
    ring
  · rw [div_lt_iff₀ q]
    simp only [strength,Stability.Realization.mass,if_pos ht]
    linarith only [mul_pos p (mul_pos z hw)]

theorem physical_linear (he : Valid J I e) :
    near I e 0 = linearBonds J (effective 0 I e) := by
  simp only [near,nearMatrix,zero_add,Finset.sum_sigma,linearBonds,effective,Pi.zero_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib,Finset.sum_smul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Bond.near,Bond.linear,(he i t ht).1,← add_smul]
  congr 1
  ring

assert_kernel_only strength
assert_kernel_only strength_pos
assert_kernel_only spring
assert_kernel_only spring_parameters
assert_kernel_only physical_linear

end TetraStereo.Engine.RingSaddle.Passage.Multi.Physical
end
