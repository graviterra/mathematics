import TetraStereo.Combinatorics.FiveShort
import TetraStereo.Combinatorics.GeoPointDomain

/-!
# The 64-site reduction in dimension five

PointTest and the final table implication are hypotheses. Neither
has been proved for all the stated inputs by the present reduction.
-/
namespace Zakharov
open Family Slice

theorem solid_of_points (test : PointTest) : SolidClassification :=
  by
    intro n b hf ho count
    exact short_cover (point_test test) hf ho count

theorem five_of_points_table (box : PointTest) (tables : FinalTable) : Stabilizes 5 :=
  five_of_arrays (solid_of_points box) (fun _ h => h.listed_of_final tables)

theorem point_obstruction (bad : ¬ Stabilizes 5) :
    (∃ r : ℕ, 9 ≤ r ∧ r ≤ 64 ∧ ∃ c : Fin 3 → Row (Fin r),
      Function.Injective (fun i l => c l i) ∧ Slice.Short c ∧ Slice.Tight c ∧ Full c ∧ HollowImage c ∧
      ¬ Narrow c ∧ ¬ ThreeLayers c ∧ ¬ solved c) ∨
    ∃ t : Face.Facet, FinalShadow t ∧ ¬ t.Listed := by
  rcases reduction bad with ns|⟨t,s,h⟩
  · left
    have no : ¬ PointTest := fun test => ns (solid_of_points test)
    unfold PointTest at no
    push Not at no
    exact no
  · exact Or.inr ⟨t,s.final_filter,h⟩

assert_kernel_only solid_of_points
assert_kernel_only five_of_points_table
assert_kernel_only point_obstruction
end Zakharov
