import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportTensor

/-!
# Eigenvector expansion and continuity of scalar multilinear forms
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal
namespace Extended

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {m : ℕ} {D : X [×m]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ X] in
theorem expand {ι : Type} [Fintype ι] (B : OrthonormalBasis ι ℝ X)
    (F : MultilinearMap ℝ (fun _ : Fin m => X) ℝ) (v : Fin m → X) :
    F v = ∑ r : Fin m → ι, (∏ i, ⟪B (r i),v i⟫_ℝ) * F (B ∘ r) := by
  have e : v = fun i => ∑ k, ⟪B k,v i⟫_ℝ • B k := funext fun i => (B.sum_repr' (v i)).symm
  calc
    F v = F (fun i => ∑ k, ⟪B k,v i⟫_ℝ • B k) := congrArg F e
    _ = _ := by
      rw [F.map_sum (α := fun _ => ι) (fun i k => ⟪B k,v i⟫_ℝ • B k)]
      exact Finset.sum_congr rfl fun r _ => F.map_smul_univ _ _

theorem continuous_form (F : MultilinearMap ℝ (fun _ : Fin m => X) ℝ) :
    Continuous F := by
  let B := stdOrthonormalBasis ℝ X
  change Continuous (fun v => F v)
  conv => arg 1; ext v; rw [expand B F v]
  apply continuous_finset_sum
  intro r _
  apply Continuous.mul _ continuous_const
  exact continuous_finset_prod _ (fun i _ => continuous_const.inner (continuous_apply i))

theorem eigen_word {A : X →L[ℝ] X} (sym : A.toLinearMap.IsSymmetric)
    {v : Fin m → X} (h : D v ≠ 0) :
    ∃ (z : Fin m → X) (w : Fin m → ℝ), (∀ i, A (z i) = w i • z i) ∧ D z ≠ 0 := by
  let B := sym.eigenvectorBasis (show Module.finrank ℝ X = Module.finrank ℝ X from rfl)
  have eq : D v = _ := expand B D.toMultilinearMap v
  rw [eq] at h
  obtain ⟨r,_,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨B ∘ r,sym.eigenvalues rfl ∘ r,fun i => sym.apply_eigenvectorBasis rfl (r i),
    right_ne_zero_of_mul ne⟩

assert_kernel_only expand
assert_kernel_only continuous_form
assert_kernel_only eigen_word

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
