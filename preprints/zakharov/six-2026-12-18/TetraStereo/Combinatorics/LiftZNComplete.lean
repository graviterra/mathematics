import TetraStereo.Combinatorics.LiftZEight
import TetraStereo.Combinatorics.LiftZNTest
import TetraStereo.Combinatorics.LiftZNBranches
import TetraStereo.Combinatorics.LiftZNProjections
import TetraStereo.Combinatorics.LiftZNProof

/-! The model-eight table implication for nineteen labels.
The twenty-label version is imported from LiftZEight. -/
namespace Zakharov.Family.LiftZ
open Ten

theorem simplex19 : CheckModel 19 model7 :=
  Nineteen.simplex Nineteen.branches Nineteen.allPairs

theorem reduced (h : ∀ s ∈ [model2,model9,model10,model11], CheckModel 19 s) : FinalTable := by
  apply all20
  intro s hs
  rcases List.mem_cons.mp hs with rfl|hs
  · exact h _ List.mem_cons_self
  rcases List.mem_cons.mp hs with rfl|hs
  · exact simplex19
  exact h _ (List.mem_cons_of_mem _ hs)

assert_kernel_only simplex19
assert_kernel_only reduced
end Zakharov.Family.LiftZ
