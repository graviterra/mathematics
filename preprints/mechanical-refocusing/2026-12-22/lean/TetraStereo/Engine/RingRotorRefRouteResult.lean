import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteCalibrate

/-!
# Two velocity inputs at one lag and only linear data at the other lags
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

theorem certify_nine [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hn : h ≠ 0) (cap : ∀ i, (I i ∪ K i).card ≤ 2)
    (hj : Nine (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (base : ∀ t ∈ L, fderiv ℝ (posMap (splitField I e H hh).complete |t|) (0,0) =
      fderiv ℝ (posMap (splitField K f P hp).complete |t|) (0,0)) :
    observation (field I e H) L = observation (field K f P) L ∧ Same I e K f := by
  obtain ⟨R,hr,cn,eq⟩ := one_calibration hf hh hp hn hj.four
  have hj' := hj
  rw [eq |h| hj.four.2.base] at hj'
  have hs := same_two cap (nine_moments p he hf hh hr cn hn hj')
  exact ⟨position_observation (splitField I e H hh).complete (splitField K f P hp).complete
    (splitField I e H hh).regular (splitField K f P hp).regular
    (fun t ht => extrapolate he hf hh hp hn hj.four hs _ (base t ht)),hs⟩

/-- Only position data are used. All derivatives are evaluated at rest.
An additional velocity input through degree five is sufficient at every
spectrum and unnecessary when the reference impulse vanishes. -/
theorem nine_iff [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) (cap : ∀ i, (I i ∪ K i).card ≤ 2) :
    observation (field I e H) L = observation (field K f P) L ↔
      Nine (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|) ∧
      ∀ t ∈ L, fderiv ℝ (posMap (splitField I e H hh).complete |t|) (0,0) =
      fderiv ℝ (posMap (splitField K f P hp).complete |t|) (0,0) := by
  refine ⟨fun ho => ?_,fun d => (certify_nine p he hf hh hp hn cap d.1 d.2).1⟩
  refine ⟨?_,fun t ht => (measured hh hp ho 0 t ht).2.base⟩
  have a := splitField I e H hh
  have b := splitField K f P hp
  have ha : |h| ∈ AddSubgroup.closure L := by
    have hm := AddSubgroup.subset_closure hl
    rcases le_total 0 h with h₁|h₁
    · rwa [abs_of_nonneg h₁]
    · rw [abs_of_nonpos h₁]
      exact (AddSubgroup.closure L).neg_mem hm
  have hv := (a.generated_iff b.complete b.regular b.work).mp ho |h| (subset_closure ha)
  change Nine (posMap a.complete |h|) (posMap b.complete |h|)
  unfold posMap
  rw [hv]
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,Or.inr ⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩

/-- Full linear refocusing at a single measured lag eliminates every
second velocity input, without a rank condition on eigenvectors. -/
theorem one_slot_iff [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) (cap : ∀ i, (I i ∪ K i).card ≤ 2)
    (hz : ∀ v, fderiv ℝ (posMap (splitField I e H hh).complete |h|) (0,0) (0,v) = 0) :
    observation (field I e H) L = observation (field K f P) L ↔
      AtRest 9 (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|) ∧
      Strip 6 (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|) ∧
      ∀ t ∈ L, fderiv ℝ (posMap (splitField I e H hh).complete |t|) (0,0) =
      fderiv ℝ (posMap (splitField K f P hp).complete |t|) (0,0) := by
  rw [nine_iff p he hf hh hp hl hn cap]
  exact ⟨fun d => ⟨d.1.1,d.1.2.1,d.2⟩,fun d => ⟨⟨d.1,d.2.1,Or.inl hz⟩,d.2.2⟩⟩

assert_kernel_only certify_nine
assert_kernel_only nine_iff
assert_kernel_only one_slot_iff

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
