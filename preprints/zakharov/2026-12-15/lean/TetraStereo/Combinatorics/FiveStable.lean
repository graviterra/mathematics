import TetraStereo.Combinatorics.FiveGrid
import TetraStereo.Combinatorics.FaceVertices
import TetraStereo.Combinatorics.CubeProject
import TetraStereo.Combinatorics.LiftZNComplete
import TetraStereo.Combinatorics.PitTen
import TetraStereo.Combinatorics.SpatEleven
import TetraStereo.Combinatorics.SpatTwelve

/-!
# Stabilization in dimension five

The geometric classification and every table implication are supplied
by proofs. The last theorem uses rational vertex arrays and the affine
integer lattice of the smallest face containing the point in question.
-/
namespace Zakharov
open Family Ten

theorem table_complete : FinalTable := by
  apply LiftZ.reduced
  intro s hs
  rcases List.mem_cons.mp hs with rfl|hs
  · exact Cube19.model
  rcases List.mem_cons.mp hs with rfl|hs
  · exact Pit.pyramid LiftZ.simplex19
  rcases List.mem_cons.mp hs with rfl|hs
  · exact SpatialLift.Eleven.model
  rw [List.mem_singleton.mp hs]
  exact SpatialLift.Twelve.model

theorem stable_five : Stabilizes 5 :=
  five_of_table table_complete

theorem through_five (d : ℕ) (h : d ≤ 5) : Stabilizes d := by
  by_cases eq : d = 5
  · exact eq.symm ▸ stable_five
  · exact through_four d (by omega)

theorem conjecture_1_6_five :
    ∃ M : ℕ, ∀ p ≥ M, p.Prime → weak p 5 = Geometric.polytopeMax 5 := by
  rw [Geometric.polytopeMax_eq]
  exact stable_five

assert_kernel_only table_complete
assert_kernel_only stable_five
assert_kernel_only through_five
assert_kernel_only conjecture_1_6_five

#print axioms Zakharov.conjecture_1_6_five
end Zakharov
