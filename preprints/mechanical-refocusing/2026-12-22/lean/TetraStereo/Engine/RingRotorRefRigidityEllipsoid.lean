import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRigidityReports
import TetraStereo.Engine.RingRotorRefVolumeTrace

/-! # Ellipsoidal means and trace criteria on the full reversing block -/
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

/-- Any linear parameterization taking the unit sphere to the quadratic unit
ellipsoid may be used to test the mean. The curvature test dispenses with
integrals in the hypothesis. -/
def Test [MeasurableSpace X] [BorelSpace X] (G : X → X) (V : X → ℝ) : Prop :=
  curvature_test G ∨
    ∃ L : X ≃L[ℝ] X, (∀ x, quadratic G (L x) = kinetic x) ∧
      ∀ r : ℝ, 0 < r → angular ((V - quadratic G) ∘ L) r ≤ 0

theorem unequal [MeasurableSpace X] [BorelSpace X]
    (hc : Complete G) (hf : ContDiff ℝ 1 G) (hv : Work G V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (test : Test G V) :
    V = quadratic G ∧ G = ⇑(fderiv ℝ G 0) := by
  apply signed_rigidity hc hf hv v0 he ht
  intro E _
  rcases test with tr|⟨D,q,h⟩
  · exact trace_criterion hc hf hv v0 he ht tr E
  exact angular_criterion hc hf hv v0 he ht D q h E

theorem unequal_reports [MeasurableSpace X] [BorelSpace X]
    (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hc : Complete G) (hf : ContDiff ℝ 1 G) (hv : Work G V)
    (he : observation F L = observation G L)
    (hw : W = resonantSpace A T L) (rev : W = flipSpace A T L)
    (g : grid L τ) (ht : 0 < τ) (test : Test (part W G) (localPotential W V)) :
    localPotential W V = quadratic (part W G) ∧
    part W G = ⇑(fderiv ℝ (part W G) 0) :=
  unequal (part_complete hc (autonomous r hl hn hv he hw)) (part_smooth hf W)
    (part_work hv W) (by simp [localPotential])
    (reversing_phase r hl hn hc hf hv he hw rev g) ht test

assert_kernel_only Test
assert_kernel_only unequal
assert_kernel_only unequal_reports

end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
