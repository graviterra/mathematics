import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessAxis
import TetraStereo.Engine.RingRotorRefWeightSpatial
import TetraStereo.Engine.RingRotorRefMixedRateVelocity

/-! # Both mixed stability rates on a fixed graph at a prescribed complete return -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network

open Multi Multi.Modal Matrix
open scoped InnerProductSpace

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] (B : Network Ω ι)
    {h : ℝ} {w : ι → ℝ}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

open Multi.MixedRate

/-- On every connected graph the same positive spring weights realize
the prescribed return and both stability exponents. Choose any unit
spatial axis. All data are ordinary bivariate position coefficients with
one velocity derivative, even at the complete return. -/
theorem quantitative_return [Nonempty Ω] [DecidableEq ι]
    (s : B.Joined Finset.univ) (hh : 0 < h) :
    ∃ w, (∀ i, 0 < w i) ∧ PairRank (profiles (degree Ω) B.vec w) ∧
      ∃ ρ : Multi.Modal.Resonance B.vec w h,
      ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y],
        B.Refocus Y w h ∧
        (∀ q v, Motion (linearBonds (B.edge Y) w) q v →
          q h = q 0 + h • B.driftVector (v 0) ∧ v h = v 0) ∧
        (∀ y : Y, ‖y‖ = 1 →
          Rates (linearBonds (B.edge Y) w) (B.edge Y) (launch (injectAxis y) ρ) h) := by
  obtain ⟨w,hw,hr,⟨ρ⟩,r⟩ := B.prescribed s hh
  exact ⟨w,hw,hr,ρ,fun Y _ _ _ =>
    ⟨r Y,fun _ _ m => B.spatial_drift (r Y) m,fun _ hy =>
      resonant_rates (B.edge_frame hy) ρ hh⟩⟩

assert_kernel_only quantitative_return
end TetraStereo.Engine.RingSaddle.Passage.Network
end
