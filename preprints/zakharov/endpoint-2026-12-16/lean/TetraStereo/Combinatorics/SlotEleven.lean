import TetraStereo.Combinatorics.SlotPattern
import TetraStereo.Combinatorics.SlotFour
import TetraStereo.Combinatorics.SlotCapCount

/-! # At least eleven maximal supports at the 124-vertex endpoint

Inside a parity class of size at least five all degrees are at least
three. The degree-three patterns are either few or all distinct. A
cyclic partition bounds the latter by seven. This gives 4m ≤ D + 7
in every parity class, without assuming uniqueness of private sites.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}

theorem seven_triples (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (sub : S ⊆ vertexColor b c) (deg : ∀ i ∈ S, degree b i = 3) : S.card ≤ 7 := by
  by_cases small : S.card ≤ 4
  · omega
  have inj := pattern_inj ho hu hn sub (by omega) (fun i hi => (deg i hi).ge) (by
    intro i hi j hj ne
    by_contra! lt
    have eq := eq_of_subset_of_card_le (@inter_subset_left _ _ (incident b i) (incident b j))
      ((deg i hi).le.trans lt)
    exact ne (eq_of_subset_of_card_le (eq ▸ inter_subset_right)
      ((deg j hj).le.trans (deg i hi).ge)))
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨F,G,H,_,_,_,eq⟩ := card_eq_three.mp (deg i hi)
  have low : S.erase i ⊆ vertexColor b c \ (F ∩ G ∩ H) := by
    intro j hj
    obtain ⟨ji,col⟩ := mem_erase.mp hj
    refine mem_sdiff.mpr ⟨sub col,?_⟩
    intro h
    apply ji
    apply inj col hi
    symm
    refine eq_of_subset_of_card_le ?_ ((deg j col).le.trans (deg i hi).ge)
    intro U mem
    have good := (mem_incident.mp mem).1
    apply mem_incident.mpr
    refine ⟨good,?_⟩
    simp only [eq,mem_insert,mem_singleton] at mem
    simp only [mem_inter] at h
    rcases mem with rfl|rfl|rfl <;> tauto
  have le := (card_le_card low).trans (cycle_outside ho hu hn (sub hi) eq)
  rw [card_erase_of_mem hi] at le
  omega

theorem strong_mass (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (c : Fin 5 → Fin 2) : 4 * (vertexColor b c).card ≤ massAt b c + 7 := by
  by_cases s : (vertexColor b c).card ≤ 3
  · have := slot_mass ho hu hn c
    omega
  by_cases four : (vertexColor b c).card = 4
  · have := four_mass ho hu hn c four
    omega
  have low (i) (hi : i ∈ vertexColor b c) : 4 ≤ degree b i + if degree b i = 3 then 1 else 0 := by
    have := degree_three ho hu hn hi (by omega)
    split <;> omega
  have le := sum_le_sum low
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,sum_boole,Nat.cast_id] at le
  have cap := seven_triples ho hu hn
    (show (vertexColor b c).filter (fun i => degree b i = 3) ⊆ vertexColor b c from
      filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  unfold massAt
  omega

theorem support_floor (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n) :
    11 ≤ (nontrivialPeaks b).card :=
  eleven_peaks ho hu hn (strong_mass ho hu hn)

assert_kernel_only seven_triples
assert_kernel_only strong_mass
assert_kernel_only support_floor
#print axioms Zakharov.Lattice.support_floor
end Zakharov.Lattice
