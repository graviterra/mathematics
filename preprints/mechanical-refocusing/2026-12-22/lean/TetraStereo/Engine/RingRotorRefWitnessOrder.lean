import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessBase

/-! # Deleting vertices without disconnecting the induced graph -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

omit [Fintype Ω] [DecidableEq ι]

omit [Fintype ι] [DecidableEq Ω] in
theorem reverse {x y : Ω} (h : B.Adj x y) : B.Adj y x := by
  obtain ⟨i,(⟨p,q⟩|⟨q,p⟩)⟩ := h
  · exact ⟨i,Or.inr ⟨q,p⟩⟩
  · exact ⟨i,Or.inl ⟨p,q⟩⟩

theorem along (h : B.Adj a b) (ha : a ∈ S) (hb : b ∈ S) {x : Ω → ℝ}
    (f : ∀ i ∈ B.edges S, x (B.l i) = x (B.r i)) : x a = x b := by
  obtain ⟨i,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := h
  · exact f i (B.mem_edges.mpr ⟨ha,hb⟩)
  · exact (f i (B.mem_edges.mpr ⟨hb,ha⟩)).symm

theorem center (ha : a ∈ S) (h : ∀ b ∈ S, a ≠ b → B.Adj a b) : B.Joined S := by
  intro x f b hb d hd
  have e (u : Ω) (hu : u ∈ S) : x a = x u := by
    by_cases z : a = u
    · rw [z]
    exact B.along (h u hu z) ha hu f
  exact (e b hb).symm.trans (e d hd)

theorem clique_join (h : B.Clique S) : B.Joined S := by
  intro x f a ha b hb
  by_cases z : a = b
  · rw [z]
  exact B.along (h a ha b hb z) ha hb f

theorem grow (hs : B.Joined S) (ha : a ∈ S) (h : B.Adj a b) : B.Joined (insert b S) := by
  intro x f d hd e he
  have r (u) (hu : u ∈ insert b S) : x a = x u := by
    rcases Finset.mem_insert.mp hu with rfl|hh
    · exact B.along h (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _) f
    exact hs x (fun i hi => f i (B.edge_sub (Finset.subset_insert _ _) hi)) _ ha _ hh
  exact (r d hd).symm.trans (r e he)

theorem boundary (hs : B.Joined S) (sub : T ⊆ S) (ha : a ∈ T) (hb : b ∈ S) (hn : b ∉ T) :
    ∃ x ∈ T, ∃ y ∈ S, y ∉ T ∧ B.Adj x y := by
  by_contra! h
  have z := hs (fun i => if i ∈ T then 1 else 0) (by
    intro i hi
    obtain ⟨l,r⟩ := B.mem_edges.mp hi
    dsimp only
    split_ifs with hl hr hr
    · rfl
    · exact (h _ hl _ r hr ⟨i,Or.inl ⟨rfl,rfl⟩⟩).elim
    · exact (h _ hr _ l hl ⟨i,Or.inr ⟨rfl,rfl⟩⟩).elim
    · rfl) a (sub ha) b hb
  simp [ha,hn] at z

theorem almost {T : Finset Ω} (hs : B.Joined S) (sub : T ⊆ S) (ht : B.Joined T)
    (ha : a ∈ T) (hne : T ≠ S) :
    ∃ U, ∃ y ∉ U, S = insert y U ∧ B.Joined U ∧ a ∈ U := by
  have gap : ¬ S ⊆ T := fun h => hne (Finset.Subset.antisymm sub h)
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp gap
  obtain ⟨u,hu,y,hy,hn,he⟩ := B.boundary hs sub ha hx hx'
  by_cases z : insert y T = S
  · exact ⟨T,y,hn,z.symm,ht,ha⟩
  exact almost hs (Finset.insert_subset hy sub) (B.grow ht hu he)
    (Finset.mem_insert_of_mem ha) z
termination_by S.card - T.card
decreasing_by
  have e := Finset.card_lt_card (show T ⊂ S from ⟨sub,gap⟩)
  rw [Finset.card_insert_of_notMem hn]
  omega

theorem drop (hs : B.Joined S) (ha : a ∈ S) (hb : b ∈ S) (ne : b ≠ a) :
    ∃ U, ∃ y ∉ U, S = insert y U ∧ B.Joined U ∧ a ∈ U := by
  apply B.almost hs (Finset.singleton_subset_iff.mpr ha)
    (B.clique_join (by simp [Clique])) (Finset.mem_singleton_self _)
  intro eq
  rw [← eq,Finset.mem_singleton] at hb
  exact ne hb

assert_kernel_only reverse
assert_kernel_only along
assert_kernel_only center
assert_kernel_only clique_join
assert_kernel_only grow
assert_kernel_only boundary
assert_kernel_only almost
assert_kernel_only drop
end TetraStereo.Engine.RingSaddle.Passage.Network
end
