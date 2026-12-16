import TetraStereo.Combinatorics.CongruentContact
import TetraStereo.Combinatorics.SlotFlat

/-! # Turning congruences modulo three into incidence bounds

In any one parity class, five or more vertices repeated modulo three
must each have at least four incident nonsingleton maximal supports.
The witnesses for the repetitions need not be in this parity class.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}
variable {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}
open Module


def RepeatedThree (b : Fin 5 → Row (Fin n)) (i : Fin n) : Prop :=
  ∃ j, i ≠ j ∧ ∀ l, b l i % 3 = b l j % 3

theorem RepeatedThree.long (hu : UnitConfig (fun i j => b j i))
    (rep : RepeatedThree b i) : LongStep b i := by
  obtain ⟨a,ne,eq⟩ := rep
  exact LongStep.of_mod_three hu ne eq

theorem repeated_contact (hu : UnitConfig (fun i j => b j i))
    (one : PrivateUnique b) (two : SharedTwo b)
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ne : i ≠ j)
    (ri : RepeatedThree b i) (rj : RepeatedThree b j) :
    3 ≤ (incident b i ∩ incident b j).card :=
  long_three hu one two hi hj ne (ri.long hu) (rj.long hu)

theorem five_long (hu : UnitConfig (fun i j => b j i))
    (one : PrivateUnique b) (two : SharedTwo b)
    (sub : S ⊆ vertexColor b c) (large : 5 ≤ S.card) (all : ∀ i ∈ S, LongStep b i)
    (hi : i ∈ S) : 4 ≤ degree b i := by
  by_contra! small
  unfold degree at small
  have common (j) (hj : j ∈ S) (ne : i ≠ j) :
      incident b i ∩ incident b j = incident b i :=
    eq_of_subset_of_card_le inter_subset_left
      ((show (incident b i).card ≤ 3 by omega).trans
        (long_three hu one two (sub hi) (sub hj) ne (all i hi) (all j hj)))
  obtain ⟨j,hj,ji⟩ := exists_mem_ne (show 1 < S.card by omega) i
  have big := long_three hu one two (sub hi) (sub hj) ji.symm (all i hi) (all j hj)
  rw [common j hj ji.symm] at big
  obtain ⟨F,G,H,fg,fh,gh,e⟩ := card_eq_three.mp
    (show (incident b i).card = 3 by omega)
  have contain (U) (hit : U ∈ ({F,G,H} : Finset (Finset (Fin n)))) : Peak b U ∧ S ⊆ U := by
    rw [← e] at hit
    refine ⟨(mem_nontrivialPeaks.mp (mem_incident.mp hit).1).1,?_⟩
    intro k hk
    by_cases ik : i = k
    · exact ik ▸ (mem_incident.mp hit).2
    have both : U ∈ incident b i ∩ incident b k := (common k hk ik).symm ▸ hit
    exact (mem_incident.mp (mem_inter.mp both).2).2
  obtain ⟨hf,sf⟩ := contain F (by simp)
  obtain ⟨hg,sg⟩ := contain G (by simp)
  obtain ⟨hh,sh⟩ := contain H (by simp)
  have le := (card_le_card (subset_inter (subset_inter sf sg) sh)).trans
    (triple_cap hu hf hg hh fg fh gh)
  omega

theorem repeated_degree (hu : UnitConfig (fun i j => b j i))
    (one : PrivateUnique b) (two : SharedTwo b)
    (sub : S ⊆ vertexColor b c) (large : 5 ≤ S.card)
    (rep : ∀ i ∈ S, RepeatedThree b i) (hi : i ∈ S) : 4 ≤ degree b i :=
  five_long hu one two sub large (fun j hj => (rep j hj).long hu) hi

assert_kernel_only RepeatedThree.long
assert_kernel_only repeated_contact
assert_kernel_only five_long
assert_kernel_only repeated_degree
#print axioms Zakharov.Lattice.repeated_degree
end Zakharov.Lattice
