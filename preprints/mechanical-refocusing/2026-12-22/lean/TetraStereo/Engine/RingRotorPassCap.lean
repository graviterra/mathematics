import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassLimit
import Mathlib.Tactic.Linarith

/-!
# Two directional costs remain identifiable with a launch budget cap
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

variable {X : Type*} {S T : Spectrum X} {U V : X → ℝ} {x y : X} {a : ℝ}


variable [TopologicalSpace X] {B : ℝ}

def below (S : Spectrum X) (B : ℝ) :=
  closure (possible S) ∩ {p : Ticket X | p.2.2 < B}

/-- Only values below a strict upper budget need agree. -/
theorem low_cost {P Q : Set ℝ} (hp : BddBelow P) (hq : BddBelow Q)
    (he : ∀ k < B, k ∈ P ↔ k ∈ Q) {r : ℝ} (hr : r ∈ P) (hb : r < B) :
    sInf P = sInf Q := by
  have hq' := (he _ hb).mp hr
  have aux {P Q : Set ℝ} (hp : BddBelow P)
      (he : ∀ k < B, k ∈ P ↔ k ∈ Q) (hr : r ∈ P) : sInf P ≤ sInf Q := by
    refine le_csInf ⟨_,(he _ hb).mp hr⟩ ?_
    intro k hk
    by_cases h : k < B
    · exact csInf_le hp ((he _ h).mpr hk)
    · exact (csInf_le hp hr).trans (hb.le.trans (not_lt.mp h))
  exact le_antisymm (aux hp he hr) (aux hq (fun k hk => (he k hk).symm) hq')

theorem below_edge (hs : Reversible (limit S) U) (ht : Reversible (limit T) V)
    (he : below S B = below T B) {k : ℝ} (hk : k ∈ S x y) (hB : k < B) :
    Edge (limit T) x y ∧ cost (limit S) x y = cost (limit T) x y := by
  have hi (r : ℝ) (h : r < B) : r ∈ limit S x y ↔ r ∈ limit T x y := by
    have h' : (x,y,r) ∈ below S B ↔ (x,y,r) ∈ below T B := by rw [he]
    simpa only [below,limit,mem_inter_iff,mem_setOf_eq,h,and_true] using h'
  obtain ⟨r,hl,hr⟩ := exists_between hB
  have hu : r ∈ limit S x y := subset_closure (s := possible S) ⟨k,hk,hl⟩
  exact ⟨⟨_,(hi r hr).mp hu⟩,low_cost (hs.lower x y) (ht.lower x y) hi hu hr⟩

theorem below_change (hs : Reversible (limit S) U) (ht : Reversible (limit T) V)
    (he : below S B = below T B)
    {k r : ℝ} (hk : k ∈ S x y) (hB : k < B) (hr : r ∈ S y x) (hB' : r < B) :
    U y - V y = U x - V x := by
  obtain ⟨e,h₁⟩ := below_edge hs ht he hk hB
  have h₂ := (below_edge hs ht he hr hB').2
  have h₃ := hs.difference (Edge.limit (S := S) (x := x) (y := y) ⟨_,hk⟩)
  linarith only [h₁,h₂,h₃,ht.difference e]


assert_kernel_only low_cost
assert_kernel_only below_edge
assert_kernel_only below_change

end TetraStereo.Engine.RingSaddle.Passage
end
