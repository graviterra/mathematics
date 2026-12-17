import TetraStereo.Combinatorics.TernarySlice

/-! # The two fresh classes of a hypothetical shortfall determine the endpoints -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}

def Chords (v : ι → Pt) (pat : Pt → Finset α) (C : Finset α) : Prop :=
  ∀ i ∈ labels v pat C, ∃ j ∈ labels v pat C, i ≠ j ∧ pat (v i) ∩ pat (v j) = C

def Inside (v : ι → Pt) (good : Pt → Prop) (pat : Pt → Finset α)
    (C : Finset α) (z : Pt) : Prop :=
  good z ∧ pat z = C ∧ ∀ i, z ≠ v i

omit [Fintype ι] in
theorem Hit.insides (hit : Hit good pat C) (cl : Steps v good pat) :
    ∃ a b, Inside v good pat C a ∧ Inside v good pat C b ∧ a ≠ b := by
  obtain ⟨u,w,gu,gw,ne,e,pc⟩ := hit
  obtain ⟨a,ga,pa,ta,na⟩ := cl gu gw ne e
  obtain ⟨b,gb,pb,tb,nb⟩ := cl gw gu ne.symm e.symm
  rw [inter_comm] at pb
  exact ⟨a,b,⟨ga,pa.trans pc,na⟩,⟨gb,pb.trans pc,nb⟩,ta.different tb ne⟩

theorem shortage (cl : Steps v good pat) (gv : ∀ i, good (v i))
    (small : (total v good pat C).card < (labels v pat C).card)
    (cap : (labels v pat C).card ≤ 4)
    (off : (labels v pat C).card = 4 → Apart v pat C)
    (hit : Hit good pat C) :
    (labels v pat C).card = 4 ∧
    (∀ i ∈ labels v pat C, ∀ j ∈ labels v pat C, old v i = old v j) ∧
    ∃ a b, ∀ z, Inside v good pat C z → z = a ∨ z = b := by
  obtain ⟨a,b,ha,hb,ne⟩ := hit.insides cl
  let O := (labels v pat C).image (old v)
  have pos : 0 < O.card := card_pos.mpr ((card_pos.mp (Nat.zero_le _ |>.trans_lt small)).image _)
  have no (z) (hz : Inside v good pat C z) : point 3 z ∉ O := by
    intro m
    obtain ⟨i,hi,e⟩ := mem_image.mp m
    exact hz.2.2 i (isolated cl gv small cap off hz.1 (gv i) hz.2.1 (mem_labels.mp hi) e.symm)
  have sub (z) (hz : Inside v good pat C z) : point 3 z ∈ total v good pat C :=
    mem_union_left _ (mem_pool.mpr ⟨_,hz.1,hz.2.1,rfl⟩)
  have eq (u w) (hu : Inside v good pat C u) (hw : Inside v good pat C w)
      (e : point 3 u = point 3 w) : u = w :=
    isolated cl gv small cap off hu.1 hw.1 hu.2.1 hw.2.1.ge e
  have diff : point 3 a ≠ point 3 b := fun t => ne (eq _ _ ha hb t)
  let Q := insert (point 3 a) (insert (point 3 b) O)
  have card : Q.card = O.card + 1 + 1 := by
    unfold Q
    rw [card_insert_of_notMem (by simp [diff,no a ha]),card_insert_of_notMem (no b hb)]
  have inc : Q ⊆ total v good pat C :=
    insert_subset_iff.mpr ⟨sub a ha,insert_subset_iff.mpr ⟨sub b hb,subset_union_right⟩⟩
  have le := card_le_card inc
  refine ⟨by omega,?_,a,b,?_⟩
  · intro i hi j hj
    exact card_le_one.mp (show O.card ≤ 1 by omega)
      _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)
  intro z hz
  have m : point 3 z ∈ Q := (eq_of_subset_of_card_le inc (by omega)).symm ▸ sub z hz
  simp only [Q,mem_insert,no z hz,or_false] at m
  exact m.imp (eq _ _ hz ha) (eq _ _ hz hb)

assert_kernel_only Hit.insides
assert_kernel_only shortage
end Zakharov.Lattice.Ternary
