import TetraStereo.Combinatorics.CongruentStep
import TetraStereo.Combinatorics.CongruentMoves
import TetraStereo.Combinatorics.CongruentSquare

/-! # How a long lattice segment changes every parity contact

There is no assumption about the number of vertices. The two bounds
on the numbers of private and shared points are explicit hypotheses.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}
variable {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}
open Module


theorem long_two (hu : UnitConfig (fun i j => b j i)) (one : PrivateUnique b)
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ne : i ≠ j)
    (li : LongStep b i) : 2 ≤ (incident b i ∩ incident b j).card := by
  obtain ⟨A,d,ai,nd,left⟩ := li.shift
  exact moved_two hu one hi hj ne ai nd left

theorem long_three (hu : UnitConfig (fun i j => b j i))
    (one : PrivateUnique b) (two : SharedTwo b)
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ne : i ≠ j)
    (li : LongStep b i) (lj : LongStep b j) :
    3 ≤ (incident b i ∩ incident b j).card := by
  have ge := long_two hu one hi hj ne li
  by_contra! few
  obtain ⟨F,G,_,fg⟩ := card_eq_two.mp
    (show (incident b i ∩ incident b j).card = 2 by omega)
  have peak (U) (h : U ∈ ({F,G} : Finset (Finset (Fin n)))) : Peak b U := by
    rw [← fg] at h
    exact (mem_nontrivialPeaks.mp (mem_incident.mp (mem_inter.mp h).1).1).1
  obtain ⟨A,d,ai,nd,left⟩ := li.shift
  obtain ⟨B,e,bj,nz,right⟩ := lj.shift
  obtain ⟨rep,sz⟩ := contact_rep hu hi hj ne
  have r := moved_middle hi hj left
  have s := moved_middle hj hi right
  rw [middle_comm b j i] at s
  have t := moved_both hi hj ai bj left right
  let q := middle b i j
  have shift (a z : Fin 5 → ℤ) (h : z ≠ 0) : a ≠ a + z :=
    fun eq => h (add_left_cancel (eq.symm.trans (add_zero a).symm))
  have st : q + e ≠ q + d + e := fun eq => shift q d nd (add_right_cancel eq)
  have ab := union_subset_union (singleton_subset_iff.mpr ai) (Finset.Subset.refl ({j} : Finset (Fin n)))
  have ac : {i} ∪ {j} ⊆ B ∪ {i} := by
    rw [union_comm ({i} : Finset (Fin n))]
    exact union_subset_union (singleton_subset_iff.mpr bj) (Finset.Subset.refl _)
  refine square_forces_three one two rep r s t sz ab ac (shift q d nd) (shift q e nz)
    (shift (q+d) e nz) st (square_diagonals q nd) F G (peak F (by simp)) (peak G (by simp)) ?_
  intro U hU inc
  have mem := incident_both hU ne inc
  rw [fg] at mem
  simpa using mem

assert_kernel_only long_two
assert_kernel_only long_three
#print axioms Zakharov.Lattice.long_three
end Zakharov.Lattice
