import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSurveyTime

/-! # Finite subfamilies of times deciding the entire survey against a fixed reference -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.TimeTest

open Set Filter Endpoint Refocus SpringRange
open scoped Topology InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {A T P D : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {L M : Set ℝ} {B : Set X}
  {h : ℝ} {x y : X}

/-- One fixed subfamily works simultaneously for every complete smooth
conservative rival on the same schedule. -/
def Decides (F : X → X) (L M : Set ℝ) :=
  ∀ (G : X → X) (V : X → ℝ), Complete G → ContDiff ℝ 1 G → Work G V →
    (observation F L = observation G L ↔ observation F M = observation G M)

theorem visible (r : Split F U A T) (hc : quiet A T L = ⊥)
    (S : Finset ℝ) (hs : (↑S : Set ℝ) ⊆ L) :
    ∃ B : Finset ℝ, S ⊆ B ∧ (↑B : Set ℝ) ⊆ L ∧
      B.card ≤ S.card + Module.finrank ℝ (quiet A T (↑S : Set ℝ)) ∧
      Decides F L (↑B : Set ℝ) := by
  obtain ⟨B,hb,hm,hk,hq⟩ := small hc S hs _ le_rfl
  refine ⟨B,hb,hm,hk,fun G V hg hd hv => ?_⟩
  constructor
  · intro he
    exact (r.phase_iff hg hd hv).mpr fun t ht => (r.phase_iff hg hd hv).mp he t (hm ht)
  intro he
  have hf : F = G := by
    funext x
    have mem := shrink (subset_closure (s := (↑B : Set ℝ))) (r.hidden hv he x)
    rw [hq] at mem
    exact sub_eq_zero.mp mem
  rw [hf]

theorem finite (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0) :
    ∃ B : Finset ℝ, h ∈ B ∧ (↑B : Set ℝ) ⊆ L ∧ Decides F L (↑B : Set ℝ) := by
  classical
  by_cases hw : resonantSpace A T L = ⊥
  · obtain ⟨B,hb,hm,_,d⟩ := visible r (by rw [quiet_eq_span r.symm hl hn]; exact hw)
      {h} (by simpa using hl)
    exact ⟨B,hb (by simp),hm,d⟩
  obtain ⟨S,hs,he⟩ := generates hw
  have sub : (↑(insert h S) : Set ℝ) ⊆ L := by rw [Finset.coe_insert]; exact insert_subset hl hs
  have eq : AddSubgroup.closure (↑(insert h S) : Set ℝ) = AddSubgroup.closure L := by
    refine le_antisymm (AddSubgroup.closure_mono sub) ?_
    rw [← he,Finset.coe_insert]
    exact AddSubgroup.closure_mono (subset_insert _ _)
  refine ⟨insert h S,by simp,sub,fun G V hg hd hv => ?_⟩
  rw [r.generated_iff hg hd hv,r.generated_iff hg hd hv,eq]

assert_kernel_only Decides
assert_kernel_only visible
assert_kernel_only finite
end TetraStereo.Engine.RingSaddle.Passage.TimeTest
end
