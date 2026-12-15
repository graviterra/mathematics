import TetraStereo.Combinatorics.EmptySimplexEquality
import TetraStereo.Combinatorics.EmptySimplexTransfer
import TetraStereo.Combinatorics.EmptySimplexNumerator

/-!
# Exactly two counting functions at prime five

This is an assertion about every admissible quotient of the indicated
type and every dilation. The choice is made once for all exponents.
-/
namespace EmptySimplexFive
open EmptySimplex

def Qualifies (S : Simplex 15) : Prop :=
  Clear S 6 ∧ Plane S 5 ∧ Nat.card ↥S.H = 25

noncomputable def counts (S : Simplex 15) (j : ℕ) := Nat.card {x // Point S j x}

theorem two_numerators (S : Simplex 15) (h : Qualifies S) :
    (∀ j, Nat.card (Layer S j) = regularCount j) ∨
      (∀ j, Nat.card (Layer S j) = exceptionalCount j) := by
  obtain ⟨G,hh,ht⟩ := transfer S h.1 h.2.1 h.2.2
  simp_rw [ht]
  exact numerator_dichotomy G hh (EmptySimplexRigidity.five_rigidity G rfl hh)

theorem two_functions (S : Simplex 15) (h : Qualifies S) :
    counts S = counts standardSimplex ∨ counts S = counts exceptionalSimplex := by
  rcases two_numerators S h with hs|he
  · left
    funext j
    apply counts_ext (n := 14) S standardSimplex _ j
    intro i
    rw [hs,standardSimplex,layer_count _ standard_rows.1,standard_numerator]
  · right
    funext j
    apply counts_ext (n := 14) S exceptionalSimplex _ j
    intro i
    rw [he,exceptionalSimplex,layer_count _ exceptional_rows.1,exceptional_numerator]

/-- Both alternatives occur, and their sixth coordinates distinguish them. -/
theorem classification :
    {f : ℕ → ℕ | ∃ S : Simplex 15, Qualifies S ∧ counts S = f} =
      {counts standardSimplex, counts exceptionalSimplex} ∧
    counts standardSimplex 6 = 38778 ∧ counts exceptionalSimplex 6 = 38781 := by
  refine ⟨?_, sixth_dilation⟩
  ext f
  simp only [Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨S,hs,rfl⟩
    exact two_functions S hs
  · rintro (rfl|rfl)
    · exact ⟨_,both_clear.1,rfl⟩
    · exact ⟨_,both_clear.2,rfl⟩

/-- For this entire family the sixth dilation is a complete test of the count sequence. -/
theorem sixth_test {S T : Simplex 15} (hS : Qualifies S) (hT : Qualifies T) :
    counts S = counts T ↔ counts S 6 = counts T 6 := by
  constructor
  · exact fun h ↦ congrFun h 6
  · obtain ⟨_,hs,he⟩ := classification
    rcases two_functions S hS with h|h <;> rcases two_functions T hT with k|k <;>
      rw [h,k] <;> simp [hs,he]

assert_kernel_only two_numerators
assert_kernel_only two_functions
assert_kernel_only classification
assert_kernel_only sixth_test
end EmptySimplexFive
