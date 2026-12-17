import TetraStereo.Combinatorics.TernaryApart
import Mathlib.Combinatorics.Hall.Finite

/-! # Residues with a unique minimal intersection below a witness

A shortage of exact-pattern representatives need not be a matching
obstruction. We can count the additional residues that have a witness
with just one minimal intersection below its pattern.
-/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}
variable {p : ι → ι} {i j : ι} {S : Finset ι}

def Alone (good : Pt → Prop) (pat : Pt → Finset α) (E C : Finset α) : Prop :=
  Bottom good pat C ∧ C ⊆ E ∧ ∀ D, Bottom good pat D → D ⊆ E → D = C

noncomputable def bank (good : Pt → Prop) (pat : Pt → Finset α) (C : Finset α) :=
  (univ : Finset Res).filter fun r =>
    ∃ x, good x ∧ Alone good pat (pat x) C ∧ point 3 x = r

noncomputable def edge (v : ι → Pt) (pat : Pt → Finset α) (p : ι → ι) (i : ι) :=
  pat (v i) ∩ pat (v (p i))

noncomputable def menu (v : ι → Pt) (good : Pt → Prop) (pat : Pt → Finset α)
    (p : ι → ι) (i : ι) :=
  (univ : Finset Res).filter fun r => r ∉ univ.image (old v) ∧
    ∃ x, good x ∧ pat x ⊆ edge v pat p i ∧ point 3 x = r

omit [Fintype α] in
@[simp] theorem mem_bank {r : Res} :
    r ∈ bank good pat C ↔ ∃ x, good x ∧ Alone good pat (pat x) C ∧ point 3 x = r := by
  simp [bank]

omit [Fintype α] in
@[simp] theorem mem_menu {r : Res} :
    r ∈ menu v good pat p i ↔ r ∉ univ.image (old v) ∧
      ∃ x, good x ∧ pat x ⊆ edge v pat p i ∧ point 3 x = r := by
  simp [menu]

omit [Fintype α] in
theorem mem_kids_iff : i ∈ kids v pat p C ↔ p i ≠ i ∧ C ⊆ edge v pat p i := by
  simp only [kids,mem_filter,mem_labels,edge,subset_inter_iff]
  tauto

theorem bank_unique {r : Res} (hc : r ∈ bank good pat C) (hd : r ∈ bank good pat D) :
    C = D := by
  obtain ⟨a,ga,ca,rfl⟩ := mem_bank.mp hc
  obtain ⟨b,gb,db,eq⟩ := mem_bank.mp hd
  by_cases d : b = a
  · subst b; exact db.2.2 _ ca.1 ca.2.1
  obtain ⟨E,he,sub⟩ := Hit.minimal (show Hit good pat (pat b ∩ pat a) from
    ⟨_,_,gb,ga,d,eq,rfl⟩)
  obtain ⟨u,w⟩ := subset_inter_iff.mp sub
  exact (ca.2.2 _ he w).symm.trans (db.2.2 _ he u)

omit [Fintype α] in
theorem fresh_bank (hc : Bottom good pat C) (hi : i ∈ S ∩ kids v pat p C) :
    fresh v good pat C ⊆ bank good pat C ∩ S.biUnion (menu v good pat p) := by
  obtain ⟨si,k⟩ := mem_inter.mp hi
  intro r hr
  obtain ⟨a,n⟩ := mem_sdiff.mp hr
  obtain ⟨x,gx,px,ex⟩ := mem_pool.mp a
  have one : Alone good pat (pat x) C := by
    rw [px]
    exact ⟨hc,Subset.rfl,fun D hd => hc.2 D hd.1⟩
  refine mem_inter.mpr ⟨mem_bank.mpr ⟨_,gx,one,ex⟩,
    mem_biUnion.mpr ⟨i,si,mem_menu.mpr ⟨n,x,gx,?_,ex⟩⟩⟩
  rw [px]
  exact (mem_kids_iff.mp k).2

assert_kernel_only bank_unique
assert_kernel_only fresh_bank
end Zakharov.Lattice.Ternary
