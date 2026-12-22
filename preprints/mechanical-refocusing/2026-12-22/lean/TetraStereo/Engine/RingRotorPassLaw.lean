import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassFlow
import TetraStereo.Engine.RingRotorPassIdentify
import TetraStereo.Engine.RingRotorPassView

/-!
# Force from the support of selected endpoint samples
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

/-- Each input consists of an unreported travel time and a launch phase. -/
abbrev Launch (X : Type) (L : Set ℝ) := L × X × X

def Complete.trials (hc : Complete F) (L : Set ℝ) : Trials X (Launch X L) where
  start p := p.2.1
  finish p := (hc.flow p.2 p.1.val).1
  kinetic p := kinetic p.2.2

theorem Complete.table (hc : Complete F) (hf : ContDiff ℝ 1 F) (L : Set ℝ) :
    (hc.trials L).spectrum = travel F L := by
  ext x y k
  constructor
  · rintro ⟨⟨t,z⟩, rfl,rfl,rfl⟩
    exact ⟨_,_,t.val,hc.run z,t.property,by simp [trials,hc.start],rfl,by simp [trials,hc.start]⟩
  · rintro ⟨q,v,t,h,ht,rfl,rfl,rfl⟩
    exact ⟨(⟨t,ht⟩,q 0,v 0),rfl,congrArg Prod.fst (hc.actual hf h t),rfl⟩

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem Complete.support (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (ρ : Measure (Launch X L × ℝ)) [ρ.IsOpenPosMeasure] :
    ((hc.trials L).report ρ).support = observation F L := by
  have ht : Continuous (hc.trials L).finish := (hc.continuous hf).fst.comp
    (show Continuous (fun p : Launch X L => (p.1.val,p.2)) by fun_prop)
  rw [(hc.trials L).support ρ (by unfold trials; fun_prop) ht
    (by unfold trials kinetic; fun_prop),hc.table hf]
  rfl

/-- Continuous time. Save only positions at departure and arrival,
and the offered upper energy budget, on trials that pass the budget
test. Both sampling measures and the time sets may be different. -/
theorem selected (hc : Complete F) (hc' : Complete G)
    (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 G) (hu : Work F U) (hv : Work G V)
    (ρ : Measure (Launch X L × ℝ)) (σ : Measure (Launch X M × ℝ))
    [ρ.IsOpenPosMeasure] [σ.IsOpenPosMeasure] (hl : Rich L)
    (he : ((hc.trials L).report ρ).support = ((hc'.trials M).report σ).support) :
    F = G ∧ ∀ x y, U y - U x = V y - V x := by
  rw [hc.support hf,hc'.support hg] at he
  exact identify hu hv hc hl he


assert_kernel_only Complete.table
assert_kernel_only Complete.support
assert_kernel_only selected

end TetraStereo.Engine.RingSaddle.Passage
end
