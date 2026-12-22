import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMultiCrossing
import TetraStereo.Engine.RingRotorRefRouteCalibrate

/-!
# A single nonlinear sample and linear readings elsewhere for E2 and E4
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

def LinearReadings (L : Set ℝ) (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y)
    (K : ι → Finset ℝ) (f : ι → ℝ → Bond X Y)
    (H P : X →L[ℝ] X) (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric) : Prop :=
  ∀ t ∈ L, fderiv ℝ (posMap (splitField I e H hh).complete |t|) (0,0) =
      fderiv ℝ (posMap (splitField K f P hp).complete |t|) (0,0)

/-- Single-lag identification only needs to happen once. A single linear
position differential suffices at every additional time. -/
theorem single_iff [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) :
    observation (field I e H) L = observation (field K f P) L ↔
      observation (field I e H) {h} = observation (field K f P) {h} ∧
      LinearReadings L I e K f H P hh hp := by
  constructor
  · intro ho
    have cap (i : ι) : (I i).card ≤ ∑ j, (I j).card :=
      Finset.single_le_sum (f := fun j => (I j).card)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    refine ⟨(Multi.positions p he hf hh hp (mem_singleton h) hn cap).mpr ?_,
      fun t ht => (measured hh hp ho 0 t ht).2.base⟩
    intro t ht
    rw [mem_singleton_iff.mp ht]
    exact induced hh hp ho _ _ hl
  rintro ⟨ho,base⟩
  have hs := Multi.identify p he hf hh hp (mem_singleton h) hn ho
  have hj := measured hh hp ho 4 h (mem_singleton h)
  exact position_observation (splitField I e H hh).complete (splitField K f P hp).complete
    (splitField I e H hh).regular (splitField K f P hp).regular
    (fun t ht => extrapolate he hf hh hp hn hj hs _ (base t ht))

/-- The reference cap may count only excess scales after cancellation. -/
theorem excess_iff [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hr : ∀ i, (excess I e K f i).card ≤ r) :
    observation (field I e H) L = observation (field K f P) L ↔
      SamePositionsOrder (4*r) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|) ∧
      LinearReadings L I e K f H P hh hp := by
  rw [single_iff p he hf hh hp hl hn,
    Multi.positions_excess p he hf hh hp (mem_singleton h) hn hr]
  simp only [Set.mem_singleton_iff,forall_eq]

theorem e2_iff [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hr : ∀ i, (I i).card ≤ r) :
    observation (field I e H) L = observation (field K f P) L ↔
      SamePositionsOrder (4*r) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|) ∧
      LinearReadings L I e K f H P hh hp :=
  excess_iff p he hf hh hp hl hn (fun i => (Finset.card_filter_le _ _).trans (hr i))

theorem e4_iff [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hc : SignedBy I e K f n) :
    observation (field I e H) L = observation (field K f P) L ↔
      SamePositionsOrder (2*n) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|) ∧
      LinearReadings L I e K f H P hh hp := by
  rw [single_iff p he hf hh hp hl hn,
    Multi.positions_signed p he hf hh hp (mem_singleton h) hn hc]
  simp only [Set.mem_singleton_iff,forall_eq]

assert_kernel_only LinearReadings
assert_kernel_only single_iff
assert_kernel_only excess_iff
assert_kernel_only e2_iff
assert_kernel_only e4_iff

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
