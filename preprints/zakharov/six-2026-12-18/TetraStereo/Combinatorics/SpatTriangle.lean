import TetraStereo.Combinatorics.SpatCorner
import TetraStereo.Combinatorics.SpatCase0
import TetraStereo.Combinatorics.SpatCase1
import TetraStereo.Combinatorics.SpatCase2
import TetraStereo.Combinatorics.SpatCase3
import TetraStereo.Combinatorics.SpatCase4
import TetraStereo.Combinatorics.SpatCase5
import TetraStereo.Combinatorics.SpatCase6
import TetraStereo.Combinatorics.SpatCase7
import TetraStereo.Combinatorics.SpatCase8
import TetraStereo.Combinatorics.SpatCase9
import TetraStereo.Combinatorics.SpatCase10
import TetraStereo.Combinatorics.SpatCase11

/-! Every full hollow lift of the side-three triangle with its three corners. -/
namespace Zakharov.Slice.Spatial.Simplex
open Family

set_option maxHeartbeats 1000000 in
theorem complete {a f d : ℤ} (h : range a f d) : Cased a f d := by
  unfold range at h
  have ⟨lo,hi⟩ : -1 ≤ a ∧ a ≤ 1 := by omega
  have ⟨lo',hi'⟩ : -1 ≤ f ∧ f ≤ 2 := by omega
  have ⟨lo'',hi''⟩ : -1 ≤ d ∧ d ≤ 2 := by omega
  interval_cases a <;> interval_cases f <;> interval_cases d <;>
    first | solve_by_elim only [complete0,complete1,complete2,complete3,complete4,complete5,
      complete6,complete7,complete8,complete9,complete10,complete11] | omega

theorem triangle {m : ℕ} {b : Fin 3 → Row (Fin m)} {i j l : Fin m}
    (hf : Full b) (ho : HollowImage b) (frame : Frame b i j l) : solved b := by
  obtain ⟨M,ok,frame',band,good⟩ := normalize ho frame
  exact M.pull ok (solve (M.full ok hf) (M.hollow ok ho) frame' band good (complete good))

assert_kernel_only complete
assert_kernel_only triangle
end Zakharov.Slice.Spatial.Simplex
