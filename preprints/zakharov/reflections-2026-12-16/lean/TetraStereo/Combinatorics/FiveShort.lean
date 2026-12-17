import TetraStereo.Combinatorics.FiveFinite
import TetraStereo.Combinatorics.GeoTinyDomain

/-!
# The twelve-level reduction in dimension five

ShortTest and the final table implication are hypotheses. Neither
has been proved for all the stated inputs by the present reduction.
-/
namespace Zakharov
open Family Slice

theorem solid_of_short (test : ShortTest) : SolidClassification :=
  by
    intro n b hf ho count
    exact short_cover test hf ho count

theorem five_of_short_table (box : ShortTest) (tables : FinalTable) : Stabilizes 5 :=
  five_of_arrays (solid_of_short box) (fun _ h => h.listed_of_final tables)

theorem short_obstruction (bad : ¬ Stabilizes 5) :
    (∃ r : ℕ, 9 ≤ r ∧ r ≤ 128 ∧ ∃ c : Fin 3 → Row (Fin r),
      Function.Injective (fun i l => c l i) ∧ Slice.Short c ∧ Full c ∧ HollowImage c ∧
      ¬ Narrow c ∧ ¬ ThreeLayers c ∧ ¬ solved c) ∨
    ∃ t : Face.Facet, FinalShadow t ∧ ¬ t.Listed := by
  rcases reduction bad with ns|⟨t,s,h⟩
  · left
    have no : ¬ ShortTest := fun test => ns (solid_of_short test)
    unfold ShortTest at no
    push Not at no
    exact no
  · exact Or.inr ⟨t,s.final_filter,h⟩

assert_kernel_only solid_of_short
assert_kernel_only five_of_short_table
assert_kernel_only short_obstruction
end Zakharov
