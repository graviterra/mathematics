import TetraStereo.Combinatorics.SlotDuplicate

/-! # At most two same-color labels in a common pair of supports

A third would give two distinct midpoints from the first label, each
carried by exactly this pair. Shared-site uniqueness forbids this.
-/
namespace Zakharov.Lattice.LowSeven
open Finset Family
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}

theorem triple_cap (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (sub : S ⊆ vertexColor b c)
    (few : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (incident b i ∩ incident b j).card ≤ 2) :
    ∀ F ∈ nontrivialPeaks b, ∀ G ∈ nontrivialPeaks b, F ≠ G → (F ∩ G ∩ S).card ≤ 2 := by
  intro F hf G hg fg
  let D := F ∩ G ∩ S
  have inc : D ⊆ S := inter_subset_right
  have fi (i : Fin n) (hi : i ∈ D) : F ∈ incident b i :=
    mem_incident.mpr ⟨hf,(mem_inter.mp (mem_inter.mp hi).1).1⟩
  have gi (i : Fin n) (hi : i ∈ D) : G ∈ incident b i :=
    mem_incident.mpr ⟨hg,(mem_inter.mp (mem_inter.mp hi).1).2⟩
  by_contra! big
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < D.card from lt_trans (by decide : 0 < 2) big)
  have shared (j) (hj : j ∈ D.erase i) : Shared b F G (middle b i j) := by
    obtain ⟨ji,mem⟩ := mem_erase.mp hj
    apply exact_contact hu (sub (inc hi)) (sub (inc mem)) ji.symm
    symm
    apply eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨fi _ hi,fi _ mem⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨gi _ hi,gi _ mem⟩)))
    simpa [fg] using few i (inc hi) j (inc mem) ji.symm
  have one : (D.erase i).card ≤ 1 := by
    refine card_le_one.mpr fun j hj k hk => ?_
    have eq := shared_unique ho hu hn (mem_nontrivialPeaks.mp hf).1
      (mem_nontrivialPeaks.mp hg).1 fg (shared k hk) (shared j hj)
    exact middle_inj hu (sub (inc hi)) (sub (inc (mem_of_mem_erase hj)))
      (sub (inc (mem_of_mem_erase hk))) eq
  rw [card_erase_of_mem hi] at one
  change 2 < D.card at big
  omega

assert_kernel_only triple_cap
#print axioms Zakharov.Lattice.LowSeven.triple_cap
end Zakharov.Lattice.LowSeven
