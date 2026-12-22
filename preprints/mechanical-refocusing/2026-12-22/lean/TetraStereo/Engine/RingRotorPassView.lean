import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassLimit
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Only accepted trials are kept, without times, velocities or rejection counts
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open MeasureTheory

/-- A family of trials. Only the two configurations and a comparison
against the initial kinetic energy will be observed. The hidden variables
may include the launch direction, momenta, time, path and trajectory class. -/
structure Trials (X Ω : Type*) where
  start : Ω → X
  finish : Ω → X
  kinetic : Ω → ℝ

namespace Trials

variable {X Ω : Type*} (D : Trials X Ω)

def spectrum : Spectrum X := fun x y =>
  {k | ∃ z, D.start z = x ∧ D.finish z = y ∧ D.kinetic z = k}

def reversible (U : X → ℝ) : Prop :=
  ∀ z, ∃ w, D.start w = D.finish z ∧ D.finish w = D.start z ∧
    D.kinetic w + U (D.start w) = D.kinetic z + U (D.start z)

theorem reverse {U : X → ℝ} (hn : ∀ z, 0 ≤ D.kinetic z)
    (h : D.reversible U) : Reversible D.spectrum U := by
  constructor
  · intro x y
    refine ⟨0,fun k hk => ?_⟩
    obtain ⟨z,_,_,rfl⟩ := hk
    exact hn z
  · rintro _ _ _ ⟨z,rfl,rfl,rfl⟩
    obtain ⟨w,e,d,f⟩ := h z
    exact ⟨w,e,d,by rw [e] at f; linarith only [f]⟩

def accepts : Set (Ω × ℝ) := {p | D.kinetic p.1 < p.2}

def printed (p : Ω × ℝ) : Ticket X := (D.start p.1,D.finish p.1,p.2)

theorem image : D.printed '' D.accepts = possible D.spectrum := by
  ext p
  obtain ⟨x,y,r⟩ := p
  constructor
  · rintro ⟨⟨z,b⟩,hz,h⟩
    simp only [printed,Prod.mk.injEq] at h
    exact ⟨_,⟨z,h.1,h.2.1,rfl⟩,h.2.2 ▸ (show D.kinetic z < b from hz)⟩
  · rintro ⟨_,⟨z,hx,hy,rfl⟩,h⟩
    refine ⟨(z,r),h,?_⟩
    exact Prod.ext hx (Prod.ext hy rfl)


variable [TopologicalSpace X] [TopologicalSpace Ω]
  [MeasurableSpace X] [MeasurableSpace Ω] [BorelSpace X] [BorelSpace Ω]
  [SecondCountableTopology X]

def report (ρ : Measure (Ω × ℝ)) : Measure (Ticket X) :=
  (ρ.restrict D.accepts).map D.printed

theorem support (ρ : Measure (Ω × ℝ)) [ρ.IsOpenPosMeasure]
    (hs : Continuous D.start) (ht : Continuous D.finish) (hc : Continuous D.kinetic) :
    (D.report ρ).support = closure (possible D.spectrum) := by
  have hp : Continuous D.printed := by unfold printed; fun_prop
  have ha : IsOpen D.accepts := isOpen_lt (hc.comp continuous_fst) continuous_snd
  rw [← D.image]
  apply le_antisymm
  · apply Measure.support_subset_of_isClosed isClosed_closure
    change ∀ᵐ p ∂(ρ.restrict D.accepts).map D.printed, p ∈ closure (D.printed '' D.accepts)
    apply (ae_map_iff hp.measurable.aemeasurable (p := fun p =>
      p ∈ closure (D.printed '' D.accepts)) isClosed_closure.measurableSet).mpr
    filter_upwards [ae_restrict_mem ha.measurableSet] with z hz
    exact subset_closure (mem_image_of_mem D.printed hz)
  · refine closure_minimal ?_ Measure.isClosed_support
    rintro _ ⟨p,hp',rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro B hb ho
    rw [report,Measure.map_apply hp.measurable ho.measurableSet,
      Measure.restrict_apply (hp.measurable ho.measurableSet)]
    exact ((ho.preimage hp).inter ha).measure_pos ρ ⟨p,hb,hp'⟩

end Trials


assert_kernel_only Trials.reverse
assert_kernel_only Trials.image
assert_kernel_only Trials.support

end TetraStereo.Engine.RingSaddle.Passage
end
