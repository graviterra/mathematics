import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorShearConverse

/-!
# A symmetry criterion for exactly what reversal can miss
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

open Metric
open scoped NNReal
variable {D J : Set X} {B C E : ℝ}

variable {P : X × X → X × X} {A : X → X} {h : ℝ}

open Endpoint


variable [FiniteDimensional ℝ X]

/-- An equivalence for consistency with energy reversal. It imposes
no claim that the candidate itself generates the surveyed paths. -/
theorem reversal_iff (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) :
    Passage.Reversible (limit (travel F L)) V ↔
      ∀ t ∈ closure L, Carries (hc.atTime t) (F-G) := by
  have eq (t : ℝ) := carries_iff (Census.symplectic hc hd hu t)
    (Census.reversible hc hd t) (hu.minus hv)
  constructor
  · intro h t ht
    apply (eq t).mpr
    intro z
    have hk : Continuous (fun s => (hc.atTime s z).1) :=
      (continuous_iff_continuousAt.mpr fun s => (hc.solves z s).continuousAt).fst
    apply closure_minimal _ (isClosed_eq ((hu.diff.sub hv.diff).continuous.comp hk)
      (continuous_const (y := (U-V) z.1))) ht
    intro s hs
    have e : Edge (travel F L) z.1 (hc.atTime s z).1 :=
      ⟨_,_,_,s,hc.run z,hs,by rw [hc.start],rfl,rfl⟩
    exact ((hu.limit L).gauge.mp h) _ _ e.limit
  · intro h
    refine Reversible.limit ((hu.reverse L).gauge.mpr ?_) hv.diff.continuous travel_nonneg
    rintro _ _ ⟨_,q,v,t,m,ht,rfl,rfl,rfl⟩
    have hi := (eq t).mp (h _ (subset_closure ht)) (q 0,v 0)
    rw [Complete.atTime,hc.actual hd m] at hi
    exact hi

/-- The entire null space of the reversal test is described by
momentum translations with conservative generators. -/
theorem unique_reversal_iff (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) :
    (∀ (G : X → X) (V : X → ℝ), Work G V →
      Passage.Reversible (limit (travel F L)) V → F = G) ↔
    (∀ (A : X → X) (W : X → ℝ), Work A W →
      (∀ t ∈ closure L, Carries (hc.atTime t) A) → A = 0) := by
  constructor
  · intro p A W hw ha
    have hm : ∀ t ∈ closure L, Carries (hc.atTime t) (F-(F-A)) := by
      simpa using ha
    exact sub_eq_self.mp (p (F-A) (U-W) (hu.minus hw)
      ((reversal_iff hc hd hu (hu.minus hw)).mpr hm)).symm
  · intro p G V hv hr
    exact sub_eq_zero.mp (p (F-G) (U-V) (hu.minus hv) ((reversal_iff hc hd hu hv).mp hr))

assert_kernel_only reversal_iff
assert_kernel_only unique_reversal_iff

end TetraStereo.Engine.RingSaddle.Passage
end
