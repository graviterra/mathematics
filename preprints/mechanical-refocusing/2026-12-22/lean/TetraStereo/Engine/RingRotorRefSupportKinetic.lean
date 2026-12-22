import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportAction

/-!
# The velocity integral equals duration times total energy
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter Census
open scoped Topology InnerProductSpace ContDiff



variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F : X → X} {V : X → ℝ} {τ : ℝ}

theorem kinetic_identity (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (z : X × X) :
    (∫ t in (0:ℝ)..τ, ‖(hc.flow z t).2‖^2) = τ*(kinetic z.2 + V z.1) := by
  have c : Continuous (fun s => lag V (hc.flow z s)) :=
    (lag_smooth hf hw).continuous.comp
      (continuous_iff_continuousAt.mpr (fun s => (hc.solves z s).continuousAt))
  have e (t : ℝ) : ‖(hc.flow z t).2‖^2 = lag V (hc.flow z t) + (kinetic z.2 + V z.1) := by
    have k := (hc.run z).energy hw 0 t
    simp only [hc.start] at k
    rw [← k]
    unfold lag kinetic
    ring
  have az := action_zero hc hf hw v0 he z
  unfold action at az
  simp_rw [e]
  rw [intervalIntegral.integral_add (c.intervalIntegrable _ _) intervalIntegrable_const,
    az,zero_add,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

assert_kernel_only kinetic_identity



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
