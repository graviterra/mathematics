import TetraStereo.Combinatorics.GeoPlaneBands
import TetraStereo.Combinatorics.GeoPlaneSites

/-!
# An integral three-level reading on a doubled triangle

The corner values have a common parity. A nonconstant reading in
[0,2] therefore takes only 0 and 2 at the corners. The middle level
lies on one of the three parallel translates of a side through two
edge midpoints. At the opposite extreme only one site is available.
-/
namespace Zakharov.Transport.Trio
open Finset Family.Plane

variable {n : ℕ} {u v x : Row (Fin n)}

private theorem middle_sites (tri : Triangle u v) (fm : Form u v x)
    (lo : ∀ i, 0 ≤ x i ∧ x i ≤ 2) (xa : ∃ i, x i = 0) (xc : ∃ i, x i = 2) :
    (∀ i, x i = 1 → u i = 1) ∨ (∀ i, x i = 1 → v i = 1) ∨
    (∀ i, x i = 1 → u i + v i = 1) := by
  obtain ⟨a,b,c,h⟩ := fm
  obtain ⟨_,⟨i,ui,vi⟩,⟨j,uj,vj⟩,⟨k,uk,vk⟩⟩ := tri
  have hi := lo i
  have hj := lo j
  have hk := lo k
  simp only [h,ui,vi,uj,vj,uk,vk,mul_zero,zero_add,add_zero] at hi hj hk
  have nz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! zero
    obtain ⟨r,hr⟩ := xa
    obtain ⟨s,hs⟩ := xc
    simp [h,zero] at hr hs
    omega
  have choices : (a=1 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b=1 ∧ c=0) ∨ (a=1 ∧ b=1 ∧ c=0) ∨
      (a= -1 ∧ b=0 ∧ c=2) ∨ (a=0 ∧ b= -1 ∧ c=2) ∨ (a= -1 ∧ b= -1 ∧ c=2) := by omega
  rcases choices with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .inl (fun i => by rw [h]; omega)
  · exact .inr (.inl (fun i => by rw [h]; omega))
  · exact .inr (.inr (fun i => by rw [h]; omega))
  · exact .inl (fun i => by rw [h]; omega)
  · exact .inr (.inl (fun i => by rw [h]; omega))
  · exact .inr (.inr (fun i => by rw [h]; omega))

theorem wide_impossible (tri : Triangle u v) (cap : ∀ a b, pop u v a b ≤ 4)
    (fm : Form u v x) (lo : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (xa : ∃ i, x i = 0) (xc : ∃ i, x i = 2)
    (sm : #(univ.filter fun i => x i = 1) ≤ 8 →
      5 ≤ #(univ.filter fun i => x i = 0) ∧ 5 ≤ #(univ.filter fun i => x i = 2)) : False := by
  have two (a b c d : ℤ) (h : ∀ i, x i = 1 → (u i = a ∧ v i = b) ∨ (u i = c ∧ v i = d)) :
      #(univ.filter fun i => x i = 1) ≤ 8 := by
    have sub : (univ.filter fun i => x i = 1) ⊆
        (univ.filter fun i => u i = a ∧ v i = b) ∪ (univ.filter fun i => u i = c ∧ v i = d) := by
      intro i hi
      simpa only [mem_union,mem_filter,mem_univ,true_and] using h i (mem_filter.mp hi).2
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (cap a b) (cap c d)))
  have mid : #(univ.filter fun i => x i = 1) ≤ 8 := by
    rcases middle_sites tri fm lo xa xc with h|h|h
    · exact two 1 0 1 1 (fun i e => by have := tri.1 i; have := h i e; omega)
    · exact two 0 1 1 1 (fun i e => by have := tri.1 i; have := h i e; omega)
    · exact two 1 0 0 1 (fun i e => by have := tri.1 i; have := h i e; omega)
  obtain ⟨t,ht,only⟩ := tri.one_extreme fm lo
  have large : 5 ≤ #(univ.filter fun i => x i = t) := by
    rcases ht with rfl|rfl
    · exact (sm mid).1
    · exact (sm mid).2
  obtain ⟨i,hi⟩ := card_pos.mp ((by decide : 0 < 5).trans_le large)
  have le : #(univ.filter fun j => x j = t) ≤ pop u v (u i) (v i) := by
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,only j i (mem_filter.mp hj).2 (mem_filter.mp hi).2⟩
  exact (show 5 ≤ 4 from large.trans (le.trans (cap _ _))).not_gt (by decide)

assert_kernel_only wide_impossible
#print axioms Zakharov.Transport.Trio.wide_impossible
end Zakharov.Transport.Trio
