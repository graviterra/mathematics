import TetraStereo.Combinatorics.FiveReduction
import TetraStereo.Combinatorics.GeoActualFinal
import TetraStereo.Combinatorics.GeoFinite

/-!
# Two bounded families of inputs suffice for dimension five

BoxTest and the final table implication are hypotheses. Neither
has been proved for all the stated inputs by the present reduction.
-/
namespace Zakharov
open Family Slice

theorem solid_of_box (test : BoxTest) : SolidClassification :=
  fun _ hf ho count => large_cover test hf ho count

def FinalTable := ∀ t : Face.Facet, FinalShadow t → t.Listed

theorem five_of_box_table (box : BoxTest) (tables : FinalTable) : Stabilizes 5 :=
  five_of_arrays (solid_of_box box) (fun _ h => h.listed_of_final tables)

theorem finite_obstruction (bad : ¬ Stabilizes 5) :
    (∃ r : ℕ, 9 ≤ r ∧ r ≤ 10633 ∧ ∃ c : Fin 3 → Row (Fin r),
      Function.Injective (fun i l => c l i) ∧ Inside c ∧ Full c ∧ HollowImage c ∧
      ¬ Narrow c ∧ ¬ ThreeLayers c ∧ ¬ solved c) ∨
    ∃ t : Face.Facet, FinalShadow t ∧ ¬ t.Listed := by
  rcases reduction bad with ns|⟨t,s,h⟩
  · left
    have no : ¬ BoxTest := fun test => ns (solid_of_box test)
    unfold BoxTest at no
    push Not at no
    exact no
  · exact Or.inr ⟨t,s.final_filter,h⟩

assert_kernel_only solid_of_box
assert_kernel_only five_of_box_table
assert_kernel_only finite_obstruction
end Zakharov
