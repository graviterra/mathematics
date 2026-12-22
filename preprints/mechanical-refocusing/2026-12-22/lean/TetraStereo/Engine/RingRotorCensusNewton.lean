import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusLocal
import TetraStereo.Engine.RingRotorVolumeShell
import TetraStereo.Engine.RingRotorPassLaw

/-!
# A single generic travel time for a fixed Newton field

The exceptional times depend only on the reference dynamics. The competing
potential, the competing schedule, and even the other reference times
can be chosen after the time outside the exceptional set has been fixed.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set MeasureTheory

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {U V : X → ℝ} {F G : X → X} {L M : Set ℝ} {h : ℝ}

/-- All the times which could occur in the closure of an ambiguous survey. -/
def failures (F : X → X) :=
  {h : ℝ | ∃ (G : X → X) (V : X → ℝ) (L M : Set ℝ), Work G V ∧
    h ∈ closure L ∧ observation F L = observation G M ∧ F ≠ G}

theorem launch_period (hc : Complete F) (hu : Work F U) (hv : Work G V)
    (hl : h ∈ closure L) (he : observation F L = observation G M) (z : X × X) :
    (U-V) (hc.atTime h z).1 = (U-V) z.1 := by
  have hk : Continuous (fun t => (hc.atTime t z).1) :=
    (continuous_iff_continuousAt.mpr fun t => (hc.solves z t).continuousAt).fst
  apply closure_minimal _ (isClosed_eq ((hu.diff.sub hv.diff).continuous.comp hk)
    (continuous_const (y := (U-V) z.1))) hl
  intro t ht
  exact learn (hu.reverse L) (hv.reverse M) hu.diff.continuous hv.diff.continuous
    travel_nonneg travel_nonneg he ⟨_,_,_,t,hc.run z,ht,by rw [hc.start],rfl,rfl⟩

theorem identify_of_invariant (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V)
    (hi : ∀ t z, (U-V) (hc.atTime t z).1 = (U-V) z.1) :
    F = G ∧ ∀ x y, U y - U x = V y - V x := by
  refine recover hu hv (hc.covers univ) (dense_univ.mono (fun _ a =>
    AddSubgroup.subset_closure a)) ?_
  rintro _ _ ⟨_,q,v,t,hm,_,rfl,rfl,rfl⟩
  simpa only [Complete.atTime,hc.actual hd hm] using hi t (q 0,v 0)

variable [FiniteDimensional ℝ X]

def newton (hc : Complete F) (hd : ContDiff ℝ 1 F) : Flow ℝ (X × X) where
  toFun := hc.atTime
  cont' := hc.continuous hd
  map_add' t s z := by rw [add_comm,hc.at_add hd]
  map_zero' := hc.start

theorem identify_of_period (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hh : h ∉ exceptional (newton hc hd) univ)
    (hl : h ∈ closure L) (he : observation F L = observation G M) :
    F = G ∧ ∀ x y, U y - U x = V y - V x := by
  refine identify_of_invariant hc hd hu hv fun t z => ?_
  exact by_contra fun hn => hh ⟨(U-V) ∘ Prod.fst,(hu.diff.sub hv.diff).continuous.comp
    continuous_fst,fun w _ => launch_period hc hu hv hl he w,t,z,trivial,hn⟩

variable [MeasurableSpace X] [BorelSpace X]

theorem failures_of_measures (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hs : denseSupports (newton hc hd)) : (failures F).Countable := by
  refine (countable_of_measures hs).mono ?_
  rintro t ⟨G,V,L,M,hv,hl,he,hne⟩
  exact by_contra fun hn => hne (identify_of_period hc hd hu hv hn hl he).1

theorem failures_of_full_support (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) {μ : Measure (X × X)} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hp : ∀ t, MeasurePreserving (hc.atTime t) μ μ) : (failures F).Countable :=
  failures_of_measures hc hd hu (of_full_support (φ := newton hc hd) hp)

/-- This countable set is shared even by all finite invariant regions.
The ambient volume itself can be infinite. -/
def bad (hc : Complete F) (hd : ContDiff ℝ 1 F) :=
  exceptionalLp (newton hc hd) volume

theorem countable_bad (hc : Complete F) (hd : ContDiff ℝ 1 F) :
    (bad hc hd).Countable :=
  countable_lp (φ := newton hc hd) (hc.phase_volume hd)

/-- One generic time in the closure of the survey suffices. -/
theorem identify (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hf : Confined U) (hv : Work G V) (hh : h ∉ bad hc hd)
    (hl : h ∈ closure L) (he : observation F L = observation G M) :
    F = G ∧ ∀ x y, U y - U x = V y - V x := by
  refine identify_of_invariant hc hd hu hv fun t z => ?_
  let E := kinetic z.2 + U z.1 + 1
  have hi (w : X × X) : hc.atTime h w ∈ shell U E ↔ w ∈ shell U E := by
    simp only [shell,mem_setOf_eq,hc.energy hu]
  have hz : z ∈ shell U E := lt_add_one (kinetic z.2 + U z.1)
  exact fixed_open (φ := newton hc hd) (μ := volume) hh (hu.open_shell E) (hf E) hi
    ((hu.diff.sub hv.diff).continuous.comp continuous_fst)
    (fun w _ => launch_period hc hu hv hl he w) t hz

theorem countable_failures (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hf : Confined U) : (failures F).Countable := by
  refine (countable_bad hc hd).mono ?_
  rintro t ⟨G,V,L,M,hv,hl,he,hne⟩
  exact by_contra fun hn => hne (identify hc hd hu hf hv hn hl he).1

/-- In particular the reference law can use just one travel time. The
two sampling laws are unknown and may differ. -/
theorem selected (hc : Complete F) (hc' : Complete G)
    (hd : ContDiff ℝ 1 F) (hd' : ContDiff ℝ 1 G)
    (hu : Work F U) (hf : Confined U) (hv : Work G V) (hh : h ∉ bad hc hd)
    (ρ : Measure (Launch X {h} × ℝ)) (σ : Measure (Launch X M × ℝ))
    [ρ.IsOpenPosMeasure] [σ.IsOpenPosMeasure]
    (he : ((hc.trials {h}).report ρ).support = ((hc'.trials M).report σ).support) :
    F = G ∧ ∀ x y, U y - U x = V y - V x := by
  rw [hc.support hd,hc'.support hd'] at he
  exact identify hc hd hu hf hv hh (subset_closure (mem_singleton _)) he

assert_kernel_only launch_period
assert_kernel_only identify_of_invariant
assert_kernel_only identify_of_period
assert_kernel_only failures_of_measures
assert_kernel_only failures_of_full_support
assert_kernel_only countable_bad
assert_kernel_only identify
assert_kernel_only countable_failures
assert_kernel_only selected

end TetraStereo.Engine.RingSaddle.Passage.Census
end
