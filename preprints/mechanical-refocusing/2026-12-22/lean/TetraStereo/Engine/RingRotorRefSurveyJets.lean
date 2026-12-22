import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSurveySchedule
import TetraStereo.Engine.RingRotorRefRouteExtrapolate

/-!
# A finite experiment against every finite rival, for any sampling schedule
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n j : ℕ}
    {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

/-- A fixed set of sampled times, independent of all rival parameters. -/
theorem finite_jets [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hh : H.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) :
    ∃ B : Finset ℝ, h ∈ B ∧ (↑B : Set ℝ) ⊆ L ∧
      ∀ (K : ι → Finset ℝ) (f : ι → ℝ → Bond X Y) (P : X →L[ℝ] X)
        (_ : Valid J K f) (hp : P.toLinearMap.IsSymmetric),
      (∀ r, (∀ i, (I i).card ≤ r) →
        (observation (field I e H) L = observation (field K f P) L ↔
        SamePositionsOrder (4*r) (posMap (splitField I e H hh).complete |h|)
          (posMap (splitField K f P hp).complete |h|) ∧
        LinearReadings B I e K f H P hh hp)) ∧
      (∀ n, SignedBy I e K f n →
        (observation (field I e H) L = observation (field K f P) L ↔
        SamePositionsOrder (2*n) (posMap (splitField I e H hh).complete |h|)
          (posMap (splitField K f P hp).complete |h|) ∧
        LinearReadings B I e K f H P hh hp)) := by
  obtain ⟨B,hb,hm,d⟩ := TimeTest.finite (splitField I e H hh) hl hn
  refine ⟨B,hb,hm,fun K f P hf hp => ?_⟩
  let g := splitField K f P hp
  have test := d _ _ g.complete g.regular g.work
  exact ⟨fun _ hr => test.trans (e2_iff p he hf hh hp hb hn hr),
    fun _ hc => test.trans (e4_iff p he hf hh hp hb hn hc)⟩

assert_kernel_only finite_jets
end Reversal
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
