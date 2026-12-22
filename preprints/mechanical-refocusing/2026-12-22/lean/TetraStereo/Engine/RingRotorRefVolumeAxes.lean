import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeRay
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Ellipsoid axes for the linearized restoring force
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

/-- A positive symmetric operator admits a linear change of variables to the
Euclidean quadratic form. The columns here scale its orthonormal eigenbasis. -/
theorem ellipsoid_map {A : X →L[ℝ] X} (sy : A.toLinearMap.IsSymmetric)
    (p : ∀ x, x ≠ 0 → 0 < ⟪A x,x⟫_ℝ) :
    ∃ L : X ≃L[ℝ] X, ∀ x y, ⟪A (L x),L y⟫_ℝ = ⟪x,y⟫_ℝ := by
  let B := sy.eigenvectorBasis (show Module.finrank ℝ X = Module.finrank ℝ X from rfl)
  let a : Fin (Module.finrank ℝ X) → ℝ := sy.eigenvalues rfl
  have e (i) : A (B i) = a i • B i := sy.apply_eigenvectorBasis rfl i
  have h (i) : 0 < a i := by
    have u := p _ (B.orthonormal.ne_zero i)
    rwa [e,real_inner_smul_left,real_inner_self_eq_norm_sq,B.orthonormal.1,one_pow,mul_one] at u
  let w := fun i => (Real.sqrt (a i))⁻¹
  have hw (i) : IsUnit (w i) := isUnit_iff_ne_zero.mpr
    (inv_ne_zero (Real.sqrt_pos.mpr (h i)).ne')
  let L := (B.toBasis.equiv (B.toBasis.isUnitSMul hw)
    (Equiv.refl (Fin (Module.finrank ℝ X)))).toContinuousLinearEquiv
  have l (i) : L (B i) = w i • B i := by
    change B.toBasis.equiv (B.toBasis.isUnitSMul hw) (Equiv.refl _) (B.toBasis i) = _
    rw [Module.Basis.equiv_apply,Module.Basis.isUnitSMul_apply]
    rfl
  have m (i j) : ⟪A (L (B i)),L (B j)⟫_ℝ = ⟪B i,B j⟫_ℝ := by
    rw [l,l,map_smul,e,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right]
    by_cases ij : i = j
    · subst j
      have z := Real.sqrt_pos.mpr (h i)
      unfold w
      field_simp
      rw [Real.sq_sqrt (h i).le]
    rw [B.orthonormal.2 ij]
    ring
  refine ⟨L,fun x y => ?_⟩
  rw [← B.sum_repr' x,← B.sum_repr' y]
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,m]

theorem ellipsoid_inverse {A : X →L[ℝ] X} {L : X ≃L[ℝ] X}
    (e : ∀ x y, ⟪A (L x),L y⟫_ℝ = ⟪x,y⟫_ℝ) :
    A.inverse = L.toContinuousLinearMap.comp L.toContinuousLinearMap.adjoint := by
  apply ContinuousLinearMap.inverse_eq
  · ext x
    apply ext_inner_right ℝ
    intro y
    obtain ⟨z,rfl⟩ := L.surjective y
    change ⟪A (L (L.toContinuousLinearMap.adjoint x)),L z⟫_ℝ = ⟪x,L z⟫_ℝ
    rw [e,ContinuousLinearMap.adjoint_inner_left]
    rfl
  ext x
  obtain ⟨u,rfl⟩ := L.surjective x
  change L (L.toContinuousLinearMap.adjoint (A (L u))) = L u
  apply congrArg L
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact e u y

assert_kernel_only ellipsoid_map
assert_kernel_only ellipsoid_inverse



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
