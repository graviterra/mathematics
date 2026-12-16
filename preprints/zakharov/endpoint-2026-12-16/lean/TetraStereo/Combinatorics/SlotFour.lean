import TetraStereo.Combinatorics.SlotFourPair

/-! # Four vertices of one parity require at least nine incidences

If all four vertices have degree two, their three partners each give a
private midpoint on an incident support. Two of these must use the same
support. There is at most one support with two private sites globally,
so all four vertices would lie on that support, exceeding its paired cap.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {i : Fin n} {c : Fin 5 → Fin 2}

theorem four_doubled (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (hi : i ∈ vertexColor b c) (four : 4 ≤ (vertexColor b c).card)
    (two : ∀ j ∈ vertexColor b c, degree b j = 2) :
    ∃ F ∈ incident b i, Doubled b F := by
  let D := (vertexColor b c).erase i
  have get (j : ↥D) : ∃ U ∈ incident b i, Site b U (middle b i j.val) := by
    obtain ⟨ji,hj⟩ := mem_erase.mp j.property
    exact four_private ho hu hn hi hj ji.symm four (two i hi) (two _ hj)
  choose U mem site using get
  have small : Fintype.card ↥(incident b i) < Fintype.card ↥D := by
    rw [Fintype.card_coe,Fintype.card_coe,show D.card = _ from card_erase_of_mem hi]
    change degree b i < _
    rw [two i hi]; omega
  obtain ⟨j,k,jk,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j => (⟨U j, mem j⟩ : ↥(incident b i))) small
  have e : U j = U k := congrArg Subtype.val eq
  exact ⟨U j,mem j,_,_,site j,e.symm ▸ site k,
    (middle_inj hu hi).ne (mem_erase.mp j.property).2 (mem_erase.mp k.property).2
      (fun h => jk (Subtype.ext h))⟩

theorem four_not_all_two (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (four : 4 ≤ (vertexColor b c).card) :
    ¬ ∀ j ∈ vertexColor b c, degree b j = 2 := by
  intro two
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (vertexColor b c).card by omega)
  obtain ⟨F,fi,df⟩ := four_doubled ho hu hn hi four two
  have all (j) (hj : j ∈ vertexColor b c) : j ∈ F := by
    obtain ⟨G,gj,dg⟩ := four_doubled ho hu hn hj four two
    rw [doubled_unique ho hu hn df dg]
    exact (mem_incident.mp gj).2
  obtain ⟨G,gi,gf⟩ := exists_mem_ne (show 1 < (incident b i).card from
    lt_of_lt_of_eq (by decide : 1 < (2 : ℕ)) (two i hi).symm) F
  have eq : incident b i = {F,G} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset fi (singleton_subset_iff.mpr gi))
    change degree b i ≤ _
    simp [two i hi,gf.symm]
  have le := paired_part ho hu hn hi fi gi (Finset.Subset.refl _)
    (fun j hj => ⟨all j (mem_erase.mp hj).2,eq ▸ inter_subset_left⟩)
  rw [card_erase_of_mem hi] at le
  omega

theorem four_mass (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (c : Fin 5 → Fin 2) (four : (vertexColor b c).card = 4) :
    9 ≤ massAt b c := by
  have low (i) (hi : i ∈ vertexColor b c) : 2 ≤ degree b i := by
    have pos := slot_positive hu hi (by omega)
    have ne : degree b i ≠ 1 := fun one =>
      (show ¬ (vertexColor b c).card ≤ 3 by omega) (single_size ho hu hn hi one)
    omega
  have not_all := four_not_all_two ho hu hn four.ge
  push_neg at not_all
  obtain ⟨i,hi,ne⟩ := not_all
  have lt : (∑ _j ∈ vertexColor b c, 2) < massAt b c :=
    sum_lt_sum low ⟨i,hi,lt_of_le_of_ne (low i hi) ne.symm⟩
  simpa [four] using Nat.succ_le_of_lt lt

assert_kernel_only four_doubled
assert_kernel_only four_not_all_two
assert_kernel_only four_mass
#print axioms Zakharov.Lattice.four_mass
end Zakharov.Lattice
