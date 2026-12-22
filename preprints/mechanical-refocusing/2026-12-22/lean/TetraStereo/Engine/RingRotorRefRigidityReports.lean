import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRigiditySign
import TetraStereo.Engine.RingRotorRefRigiditySmooth

/-! # Smooth rigidity on the whole reversing space from closed reports -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G : X → X} {U V : X → ℝ} {W : Submodule ℝ X}
  {A T : X →L[ℝ] X} {L : Set ℝ} {τ h ν : ℝ}

open Refocus SpringRange

open Real

/-- The discrepancy is determined at every ambient position by the
linearized frequency on the reversing space. -/
theorem global_difference (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hv : Work G V) (he : observation F L = observation G L)
    (hw : W = resonantSpace A T L)
    (e : ∀ w, part W G w = (-ν^2) • w) (x : X) :
    F x - G x = A (W.starProjection x) + ν^2 • W.starProjection x := by
  have a : W.starProjection (F x) = A (W.starProjection x) := by
    rw [hw,← quiet_eq_resonantSpace r.symm (subset_closure hl) hn]
    exact r.project_force (subset_closure hl) hn x
  have b : W.starProjection (G x) = (-ν^2) • W.starProjection x :=
    congrArg W.subtype ((autonomous r hl hn hv he hw x).trans (e _))
  have m : F x - G x ∈ W := hw.symm ▸ r.hidden_resonant hl hn hv he x
  nth_rw 1 [← Submodule.starProjection_eq_self_iff.mpr m]
  rw [map_sub,a,b,neg_smul,sub_neg_eq_add]

/-- The first alternative assumes an isotropic Hessian. The second
needs only its upper bound below the third harmonic. -/
theorem from_reports (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hc : Complete G) (hf : ContDiff ℝ 1 G) (hv : Work G V)
    (he : observation F L = observation G L)
    (hw : W = resonantSpace A T L) (rev : W = flipSpace A T L)
    (g : grid L τ) (ht : 0 < τ) (hp : 0 < ν)
    (test : (∀ w, fderiv ℝ (part W G) 0 w = (-ν^2) • w) ∨
      (ν = π/τ ∧ ∀ w : W, w ≠ 0 →
        -⟪fderiv ℝ (part W G) 0 w,w⟫_ℝ < 9 * (π/τ)^2 * ‖w‖^2)) :
    (∀ w : W, V w = V 0 + ν^2 * ‖w‖^2 / 2) ∧
    (∀ w, part W G w = (-ν^2) • w) ∧
    ∀ x, F x - G x = A (W.starProjection x) + ν^2 • W.starProjection x := by
  have c := part_complete hc (autonomous r hl hn hv he hw)
  have s := part_smooth hf W
  have p := part_work hv W
  have z : localPotential W V 0 = 0 := by simp [localPotential]
  have a := reversing_phase r hl hn hc hf hv he hw rev g
  have lin : ∀ w, fderiv ℝ (part W G) 0 w = (-ν^2) • w := by
    rcases test with e | ⟨rfl,u⟩
    · exact e
    exact curvature c s p z a ht u
  obtain ⟨pot,force⟩ := smooth_isotropic c s p z a ht hp lin
  refine ⟨fun w => ?_,force,global_difference r hl hn hv he hw force⟩
  have b := pot w
  unfold localPotential at b
  linarith

assert_kernel_only global_difference
assert_kernel_only from_reports

end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
