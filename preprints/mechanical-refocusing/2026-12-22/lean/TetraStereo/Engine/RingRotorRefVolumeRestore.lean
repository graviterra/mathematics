import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeAxes

/-!
# The normalized linearization and discrepancy gradient
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace ContDiff



variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : X → X} {V : X → ℝ} {τ E : ℝ}
  [FiniteDimensional ℝ X]

/-- In the work convention the Hessian of the potential is the negative force derivative. -/
def curvatureMap (F : X → X) (x : X) : X →L[ℝ] X := -fderiv ℝ F x

theorem restoring_axes (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ) :
    ∃ L : X ≃L[ℝ] X, (∀ x, quadratic F (L x) = kinetic x) ∧
    (curvatureMap F 0).inverse = L.toContinuousLinearMap.comp L.toContinuousLinearMap.adjoint := by
  have sy : (curvatureMap F 0).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪-fderiv ℝ F 0 x,y⟫_ℝ = ⟪x,-fderiv ℝ F 0 y⟫_ℝ
    rw [inner_neg_left,inner_neg_right,Census.symmetric hw hf,real_inner_comm x]
  have p (x : X) (hx : x ≠ 0) : 0 < ⟪curvatureMap F 0 x,x⟫_ℝ := by
    have a := quadratic_bound hc hf hw v0 he ht x
    have z : 0 < 4 * ‖x‖^2 := by positivity
    have u := pos_of_mul_pos_right (z.trans_le a) (sq_nonneg τ)
    change 0 < ⟪-fderiv ℝ F 0 x,x⟫_ℝ
    rw [inner_neg_left]
    unfold quadratic at u
    linarith
  obtain ⟨L,e⟩ := ellipsoid_map sy p
  refine ⟨L,fun x => ?_,ellipsoid_inverse e⟩
  have a : ⟪-fderiv ℝ F 0 (L x),L x⟫_ℝ = ⟪x,x⟫_ℝ := e x x
  rw [inner_neg_left,real_inner_self_eq_norm_sq] at a
  exact congrArg (fun r : ℝ => r/2) a

omit [FiniteDimensional ℝ X] in
theorem kinetic_gradient (x : X) : HasFDerivAt kinetic (innerSL ℝ x) x := by
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul ((2:ℝ)⁻¹) using 1
  · funext y
    simp [kinetic,div_eq_inv_mul]
  ext y
  simp [two_smul]
  ring

variable (L : X →L[ℝ] X)

def excessGradient (F : X → X) (x : X) := L.adjoint (-F (L x)) - x

theorem excess_gradient (hw : Work F V) (q : ∀ x, quadratic F (L x) = kinetic x)
    (x : X) : HasFDerivAt ((V - quadratic F) ∘ L) (innerSL ℝ (excessGradient L F x)) x := by
  have a := ((hw (L x)).comp x L.hasFDerivAt).sub (kinetic_gradient x)
  convert a using 1
  · funext y
    exact congrArg (V (L y) - ·) (q y)
  ext y
  simp [excessGradient,ContinuousLinearMap.adjoint_inner_left]

assert_kernel_only curvatureMap
assert_kernel_only restoring_axes
assert_kernel_only kinetic_gradient
assert_kernel_only excessGradient
assert_kernel_only excess_gradient



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
