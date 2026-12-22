import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeScale

/-!
# The phase volume law for an antipodal flow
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
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- Each positive energy sublevel has exactly the phase volume and the integrated
Hamiltonian of its tangent oscillator. -/
theorem volume_law (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    {E : ℝ} (hE : 0 < E) :
    volume (shell V E) = volume (shell (quadratic F) E) ∧
    (∫ z in shell V E, H V z) = ∫ z in shell (quadratic F) E, H (quadratic F) z := by
  have b : Bound V τ := fun x => coercive hc hf hw v0 he ht x
  have q := quadratic_bound hc hf hw v0 he ht
  have d : HasDerivAt (J (quadratic F)) (volume.real (shell V E)) E :=
    (J_deriv hc hf hw v0 he ht E hE).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hE] with D hD
      exact (J_eq_quadratic hc hf hw v0 he ht hD).symm)
  let m := volume.real (shell (quadratic F) E)
  have mn : IsLocalMin (fun D => J (quadratic F) D - (J (quadratic F) E + (D-E)*m)) E := by
    filter_upwards with D
    simpa [m] using sub_nonneg.mpr (q.support ht (quadratic_cont F) E D)
  have r := mn.hasDerivAt_eq_zero
    (d.sub ((((hasDerivAt_id' E).sub_const E).mul_const m).const_add (J (quadratic F) E)))
  have eq : volume.real (shell V E) = volume.real (shell (quadratic F) E) := by
    simpa [m] using sub_eq_zero.mp r
  refine ⟨(ENNReal.toReal_eq_toReal_iff' (b.confined ht E) (q.confined ht E)).mp eq,?_⟩
  have j := J_eq_quadratic hc hf hw v0 he ht hE
  rw [b.J_eq ht hw.diff.continuous E,q.J_eq ht (quadratic_cont F) E,eq] at j
  linarith

assert_kernel_only volume_law



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
