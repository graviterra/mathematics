import TetraStereo.Combinatorics.SlotContact
import TetraStereo.Combinatorics.PairMidpoint

/-! # Moving two endpoints of an integral midpoint

Changing one endpoint by twice an integral vector moves the midpoint
by that vector. If each replacement still uses its original endpoint,
the four supports form a monotone square under inclusion.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}
variable {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}
open Module


def PrivateUnique (b : Fin 5 → Row (Fin n)) : Prop :=
  ∀ F, Peak b F → ∀ {x y}, Site b F x → Site b F y → x = y

def SharedTwo (b : Fin 5 → Row (Fin n)) : Prop :=
  ∀ F G, Peak b F → Peak b G → F ≠ G → ∀ {x y z},
    Shared b F G x → Shared b F G y → Shared b F G z → x = y ∨ x = z ∨ y = z

theorem moved_middle {d : Fin 5 → ℤ} (hi : i ∈ vertexColor b c)
    (hj : j ∈ vertexColor b c) (move : Represents b A (fun l => b l i + 2 * d l)) :
    Represents b (A ∪ {j}) (middle b i j + d) := by
  refine midpoint_rep move (pair_vertex b j) ?_
  intro l
  simp only [Pi.add_apply]
  have := middle_eq hi hj l
  omega

theorem moved_both {d e : Fin 5 → ℤ} (hi : i ∈ vertexColor b c)
    (hj : j ∈ vertexColor b c) (ai : i ∈ A) (bj : j ∈ B)
    (left : Represents b A (fun l => b l i + 2 * d l))
    (right : Represents b B (fun l => b l j + 2 * e l)) :
    Represents b ((A ∪ {j}) ∪ (B ∪ {i})) (middle b i j + d + e) := by
  rw [show (A ∪ {j}) ∪ (B ∪ {i}) = A ∪ B by ext x; simp only [mem_union,mem_singleton]; aesop]
  refine midpoint_rep left right ?_
  intro l
  simp only [Pi.add_apply]
  have := middle_eq hi hj l
  omega

theorem square_diagonals {d e : Fin 5 → ℤ} (q : Fin 5 → ℤ) (nd : d ≠ 0) :
    q ≠ q + d + e ∨ q + d ≠ q + e := by
  by_contra! bad
  apply nd
  funext l
  have a := congrFun bad.1 l
  have b := congrFun bad.2 l
  simp only [Pi.add_apply,Pi.zero_apply] at *
  omega

theorem moved_two (hu : UnitConfig (fun i j => b j i)) (one : PrivateUnique b)
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ne : i ≠ j)
    {d : Fin 5 → ℤ} (ai : i ∈ A) (nd : d ≠ 0)
    (left : Represents b A (fun l => b l i + 2 * d l)) :
    2 ≤ (incident b i ∩ incident b j).card := by
  by_contra! small
  obtain ⟨F,hf⟩ := contact hu hi hj ne
  have peak := (mem_nontrivialPeaks.mp (mem_incident.mp (mem_inter.mp hf).1).1).1
  have sub : incident b i ∩ incident b j ⊆ {F} :=
    fun U h => mem_singleton.mpr (card_le_one.mp (by omega) U h F hf)
  have first := private_contact hu hi hj ne sub
  have inc : ({i} ∪ {j}) ⊆ A ∪ {j} := union_subset_union (singleton_subset_iff.mpr ai)
    (Finset.Subset.refl _)
  have second : Site b F (middle b i j + d) := by
    refine ⟨peak,_,moved_middle hi hj left,
      lt_of_lt_of_le (contact_rep hu hi hj ne).2 (card_le_card inc),?_⟩
    intro U hU t
    exact mem_singleton.mp (sub (incident_both hU ne (inc.trans t)))
  exact nd (add_left_cancel ((one F peak first second).symm.trans (add_zero _).symm))

assert_kernel_only moved_middle
assert_kernel_only moved_both
assert_kernel_only square_diagonals
assert_kernel_only moved_two
#print axioms Zakharov.Lattice.moved_two
end Zakharov.Lattice
