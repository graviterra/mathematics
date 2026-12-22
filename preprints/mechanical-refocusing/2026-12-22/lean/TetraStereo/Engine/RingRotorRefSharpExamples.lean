import TetraStereo.Engine.RingRotorRefSharpCancel
import TetraStereo.Engine.RingRotorRefMultiGrids

/-!
# Four-cycle pairs for every positive support cap

A translated second pair of profiles prevents any edge permutation
from relating the mixtures, while keeping the leading errors opposite.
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

def unitProfile : Profile where
  nodes := {1}
  mass _ := 1
  pos := by simp
  positive := by simp
  total := by simp

def first (g : Grids r) : RingData := fun i =>
  if i = 1 then g.E else if i = -1 then g.TO else unitProfile

def second (g : Grids r) : RingData := fun i =>
  if i = 1 then g.O else if i = -1 then g.TE else unitProfile

variable (g : Grids r)

theorem first_card (hr : 1 ≤ r) (i : ZMod 4) : (nodes (first g) i).card ≤ r := by
  unfold nodes first
  split
  · exact g.e_card.le
  split
  · exact g.to_card.le
  · simpa [unitProfile] using hr

theorem second_card (hr : 1 ≤ r) (i : ZMod 4) : (nodes (second g) i).card ≤ r := by
  unfold nodes second
  split
  · exact g.o_card.le
  split
  · exact g.te_card.le
  · simpa [unitProfile] using hr

theorem agree : Agree (2*r-1) (first g) (second g) := by
  intro i j hj
  unfold first second
  split
  · exact g.eq _ hj
  split
  · exact (g.teq _ hj).symm
  · rfl

theorem disagree :
    (first g 1).mom (2*r-1) ≠ (second g 1).mom (2*r-1) := by
  simpa [first, second] using g.unequal

theorem balanced : Balanced (2*r-1) (first g) (second g) := by
  intro i
  have h : (-1 : ZMod 4) ≠ 1 := by decide
  by_cases ha : i = 1
  · simpa [first,second,ha,h] using g.balance
  by_cases hb : i = -1
  · simpa [first,second,hb,h,add_comm] using g.balance
  · have hc : -i ≠ 1 := by rwa [Ne,neg_eq_iff_eq_neg]
    simp [first,second,ha,hb,hc]

theorem no_relabel (hr : 1 ≤ r) (hg : 1 ∉ g.O.nodes) :
    ∃ u ∈ nodes (second g) 1, ∀ i, u ∉ nodes (first g) i := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < g.O.nodes.card by rw [g.o_card]; exact hr)
  refine ⟨u,by simpa [nodes,second] using hu,?_⟩
  intro i
  unfold nodes first
  split
  · exact fun h => Finset.disjoint_left.mp g.apart h hu
  split
  · exact fun h => Finset.disjoint_left.mp g.separate h hu
  · intro h
    have he : u = 1 := Finset.mem_singleton.mp h
    exact hg (he ▸ hu)

theorem full_jet (hr : 1 ≤ r) (i : ℕ) (hi : i ≤ 4*r+2) :
    iteratedFDeriv ℝ i ((spec (Y := Y) (first g)).atTime (2*π)) 0 =
      iteratedFDeriv ℝ i ((spec (second g)).atTime (2*π)) 0 :=
  phase_agreement (agree g) (balanced g) i (by omega)

/-- For every support cap there are two labelled square mixtures, even
with different global sets of radii, which the entire phase jet through
degree 4r+2 cannot distinguish. -/
theorem examples (r : ℕ) (hr : 1 ≤ r) :
    ∃ p q : RingData, (∀ i, (nodes p i).card ≤ r) ∧ (∀ i, (nodes q i).card ≤ r) ∧
      (∃ u ∈ nodes q 1, ∀ i, u ∉ nodes p i) ∧
      (p 1).mom (2*r-1) ≠ (q 1).mom (2*r-1) ∧
      ∀ i ≤ 4*r+2, iteratedFDeriv ℝ i ((spec (Y := Y) p).atTime (2*π)) 0 =
        iteratedFDeriv ℝ i ((spec q).atTime (2*π)) 0 := by
  obtain ⟨d,hd⟩ := grids r hr
  exact ⟨first d, second d, first_card d hr, second_card d hr, no_relabel d hr hd,
    disagree d, full_jet d hr⟩

assert_kernel_only first_card
assert_kernel_only second_card
assert_kernel_only agree
assert_kernel_only disagree
assert_kernel_only balanced
assert_kernel_only no_relabel
assert_kernel_only full_jet
assert_kernel_only examples
end Sharp
end TetraStereo.Engine.RingSaddle.Passage
end
