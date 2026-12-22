import TetraStereo.Engine.RingRotorRefSharpStill
import TetraStereo.Engine.RingRotorRefMultiResult

/-!
# Exact separation order for the sharp families

At time two pi every phase derivative through degree 4r+2 agrees, but
the restricted position data of degree 4r+3 already separate the two rings.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Filter Asymptotics
open scoped Topology
open Real Refocus MassCycle MassCycle.Square
open scoped InnerProductSpace

namespace Sharp

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {x y p : Positions 4 Y} {i : ZMod 4} {u : ℝ}
    {r : ℕ}
open Endpoint

variable {p q : RingData} [Nontrivial Y]

theorem strips_differ (hr : ∀ i, (nodes p i).card ≤ r) (h : nodes p ≠ nodes q) :
    ¬ SamePositionsOrder (4*r)
      (posMap (spec (Y := Y) p) (2*π)) (posMap (spec q) (2*π)) := by
  intro e
  have hs : (0 : Positions 4 Y →L[ℝ] Positions 4 Y).toLinearMap.IsSymmetric :=
    by intro x y; simp
  have ht : 0 < 2*π := by positivity
  have a := Multi.certify (Exchange.tested Y) (valid p) (valid q) hs hs
    (Set.mem_singleton (2*π)) ht.ne' (r := r)
    (fun i => (Finset.card_filter_le ..).trans (hr i))
  apply h
  refine (a ?_).2.1
  intro t hmem
  rw [Set.mem_singleton_iff.mp hmem,abs_of_pos ht]
  exact e

omit [Nontrivial Y] in
theorem first_difference
    (a : MatchAt (4*r+2) ((spec (Y := Y) p).atTime (2*π)) ((spec q).atTime (2*π)))
    (b : ¬ SamePositionsOrder (4*r)
      (posMap (spec (Y := Y) p) (2*π)) (posMap (spec q) (2*π))) :
    iteratedFDeriv ℝ (4*r+3) (posMap (spec (Y := Y) p) (2*π)) 0 ≠
      iteratedFDeriv ℝ (4*r+3) (posMap (spec q) (2*π)) 0 := by
  intro c
  apply b
  have e : MatchAt (4*r+3) (posMap (spec (Y := Y) p) (2*π)) (posMap (spec q) (2*π)) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with h|h
    · exact a.posMap (analytic p) (analytic q) i (by omega)
    · exact h.symm ▸ c
  exact e.positions_order (posMap_analytic _ (analytic p) _).contDiff
    (posMap_analytic _ (analytic q) _).contDiff

theorem surveys_differ (h : nodes p ≠ nodes q) {L : Set ℝ} {t : ℝ}
    (ht : t ∈ L) (hn : t ≠ 0) :
    observation (force (Y := Y) p) L ≠ observation (force q) L := by
  have hs : (0 : Positions 4 Y →L[ℝ] Positions 4 Y).toLinearMap.IsSymmetric :=
    by intro x y; simp
  intro e
  exact h (Multi.identify (Exchange.tested Y) (valid p) (valid q) hs hs ht hn e).1

/-- Sharpness for every positive support bound. One inverse squared scale
in the second ring occurs nowhere in the first, so no relabelling can
match their multisets. Both rings are compared at the same phase input. -/
theorem sharpness (r : ℕ) (hr : 1 ≤ r) :
    ∃ p q : RingData,
      (∀ i, (nodes p i).card ≤ r) ∧ (∀ i, (nodes q i).card ≤ r) ∧
      (∃ u ∈ nodes q 1, ∀ i, u ∉ nodes p i) ∧
      MatchAt (4*r+2) ((spec (Y := Y) p).atTime (2*π)) ((spec q).atTime (2*π)) ∧
      AtRest (4*r+4) (posMap (spec (Y := Y) p) (2*π)) (posMap (spec q) (2*π)) ∧
      ¬ SamePositionsOrder (4*r)
        (posMap (spec (Y := Y) p) (2*π)) (posMap (spec q) (2*π)) ∧
      iteratedFDeriv ℝ (4*r+3) (posMap (spec (Y := Y) p) (2*π)) 0 ≠
        iteratedFDeriv ℝ (4*r+3) (posMap (spec q) (2*π)) 0 ∧
      observation (force (Y := Y) p) {2*π} ≠ observation (force q) {2*π} := by
  obtain ⟨g,hg⟩ := grids r hr
  let p := first g
  let q := second g
  have a := first_card g hr
  have b := second_card g hr
  have c := no_relabel g hr hg
  have d := full_jet (Y := Y) g hr
  have h : nodes p ≠ nodes q := by
    obtain ⟨u,hu,hv⟩ := c
    intro e
    apply hv 1
    rwa [e]
  have f := strips_differ (Y := Y) a h
  exact ⟨p,q,a,b,c,d,rest_jet g hr,f,first_difference d f,surveys_differ h
    (Set.mem_singleton (2*π)) (by positivity)⟩

assert_kernel_only strips_differ
assert_kernel_only first_difference
assert_kernel_only surveys_differ
assert_kernel_only sharpness
end Sharp
end TetraStereo.Engine.RingSaddle.Passage
end
