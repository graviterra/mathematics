import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusRegular
import TetraStereo.Engine.RingRotorCensusNewton

/-!
# One generic travel time for any complete conservative reference

In finite dimension every complete C¹ conservative reference has a
countable exceptional set. Including one time outside this set in
the closure of the survey suffices to identify the force everywhere.
The potential need not be confining or bounded below.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set MeasureTheory Filter

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]
  {U V : X → ℝ} {F G : X → X} {L M : Set ℝ} {h : ℝ}

/-- Neither completeness nor continuous differentiability is imposed
on the competitor. Its potential must have the stated derivative. -/
theorem generic (hc : Complete F) (hd : ContDiff ℝ 1 F) (hu : Work F U) (hv : Work G V)
    (hh : h ∉ exceptions hc) (hl : h ∈ closure L) (he : observation F L = observation G M) :
    F = G ∧ ∀ x y, U y - U x = V y - V x := by
  have hz (x : X) : fderiv ℝ (U-V) x = 0 :=
    flat_patch hc hd (z := (x,0)) (hu.diff.sub hv.diff) hh
      (Eventually.of_forall (launch_period hc hu hv hl he))
  refine ⟨funext fun x => force_of_gradient hu hv x (hz x),fun x y => ?_⟩
  have hh' : U y - V y = U x - V x :=
    is_const_of_fderiv_eq_zero (hu.diff.sub hv.diff) hz y x
  linarith only [hh']

theorem countable_ambiguities (hc : Complete F) (hd : ContDiff ℝ 1 F) (hu : Work F U) :
    (failures F).Countable := by
  refine (countable_exceptions hc hd hu).mono ?_
  rintro t ⟨G,V,L,M,hv,hl,he,hne⟩
  exact by_contra fun hn => hne (generic hc hd hu hv hn hl he).1

/-- A single travel time and unknown full-support distributions of the
initial conditions and offered budgets. The competitor may use other
travel times and a different full-support law. -/
theorem generic_selected [MeasurableSpace X] [BorelSpace X] (hc : Complete F) (hc' : Complete G)
    (hd : ContDiff ℝ 1 F) (hd' : ContDiff ℝ 1 G)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ exceptions hc)
    (ρ : Measure (Launch X {h} × ℝ)) (σ : Measure (Launch X M × ℝ))
    [ρ.IsOpenPosMeasure] [σ.IsOpenPosMeasure]
    (he : ((hc.trials {h}).report ρ).support = ((hc'.trials M).report σ).support) :
    F = G ∧ ∀ x y, U y - U x = V y - V x := by
  rw [hc.support hd,hc'.support hd'] at he
  exact generic hc hd hu hv hh (subset_closure (mem_singleton _)) he

assert_kernel_only generic
assert_kernel_only countable_ambiguities
assert_kernel_only generic_selected

end TetraStereo.Engine.RingSaddle.Passage.Census
end
