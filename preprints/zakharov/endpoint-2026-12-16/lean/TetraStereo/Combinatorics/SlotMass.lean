import TetraStereo.Combinatorics.SlotCycle
import TetraStereo.Combinatorics.SlotFlat

/-! # Minimum degrees and a count by parity class -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}


theorem triple_size (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (three : degree b i = 3) : (vertexColor b c).card ≤ 10 := by
  obtain ⟨F,G,H,fg,fh,gh,eq⟩ := card_eq_three.mp three
  have peak (U) (h : U ∈ incident b i) : Peak b U :=
    (mem_nontrivialPeaks.mp (mem_incident.mp h).1).1
  have cap := triple_cap hu (peak F (by simp [eq])) (peak G (by simp [eq]))
    (peak H (by simp [eq])) fg fh gh
  have out := cycle_outside ho hu hn hi eq
  have sub : vertexColor b c ⊆ (vertexColor b c \ (F ∩ G ∩ H)) ∪ (F ∩ G ∩ H) := by
    intro j hj
    by_cases h : j ∈ F ∩ G ∩ H
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add out cap))

theorem degree_two (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (many : 4 ≤ (vertexColor b c).card) : 2 ≤ degree b i := by
  have := slot_positive hu hi (by omega)
  have := single_size ho hu hn hi
  omega

theorem degree_three (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (many : 5 ≤ (vertexColor b c).card) : 3 ≤ degree b i := by
  have := degree_two ho hu hn hi (by omega)
  have := pair_size ho hu hn hi
  omega

theorem degree_four (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (many : 11 ≤ (vertexColor b c).card) : 4 ≤ degree b i := by
  have := degree_three ho hu hn hi (by omega)
  have := triple_size ho hu hn hi
  omega

theorem mass_min {d : ℕ} (low : ∀ i ∈ vertexColor b c, d ≤ degree b i) :
    d * (vertexColor b c).card ≤ massAt b c := by
  simpa [massAt,mul_comm] using sum_le_sum low

theorem triple_mass (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (three : (vertexColor b c).card = 3) : 5 ≤ massAt b c := by
  by_cases h : ∃ i ∈ vertexColor b c, degree b i = 1
  · obtain ⟨i,hi,one⟩ := h
    have low (j) (hj : j ∈ (vertexColor b c).erase i) : 2 ≤ degree b j := by
      obtain ⟨ne,col⟩ := mem_erase.mp hj
      have := slot_positive hu col (by omega)
      have a : degree b j ≠ 1 := fun e => ne (single_unique ho hu hn col hi three.ge e one)
      omega
    have le := sum_le_sum low
    rw [sum_const,card_erase_of_mem hi,three,smul_eq_mul] at le
    unfold massAt
    rw [←add_sum_erase _ _ hi,one]
    omega
  push Not at h
  have le := mass_min (b:=b) (c:=c) (d:=2) (fun i hi => by
    have := slot_positive hu hi (by omega)
    have := h i hi
    omega)
  omega

theorem slot_mass (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (c : Fin 5 → Fin 2) :
    7 * (vertexColor b c).card ≤ 2 * massAt b c + 12 := by
  by_cases a : (vertexColor b c).card ≤ 1
  · omega
  by_cases b₂ : (vertexColor b c).card = 2
  · have := mass_min (b:=b) (c:=c) (fun _ hi => slot_positive hu hi (by omega))
    omega
  by_cases b₃ : (vertexColor b c).card = 3
  · have := triple_mass ho hu hn b₃
    omega
  by_cases b₄ : (vertexColor b c).card = 4
  · have := mass_min (b:=b) (c:=c) (fun _ hi => degree_two ho hu hn hi (by omega))
    omega
  by_cases b₅ : (vertexColor b c).card ≤ 10
  · have := mass_min (b:=b) (c:=c) (fun _ hi => degree_three ho hu hn hi (by omega))
    omega
  have := mass_min (b:=b) (c:=c) (fun _ hi => degree_four ho hu hn hi (by omega))
  omega

assert_kernel_only triple_size
assert_kernel_only slot_mass
#print axioms Zakharov.Lattice.slot_mass
end Zakharov.Lattice
