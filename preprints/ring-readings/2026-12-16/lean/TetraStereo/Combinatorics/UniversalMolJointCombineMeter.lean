import TetraStereo.Combinatorics.UniversalMolJointCombine
import TetraStereo.Combinatorics.UniversalMolJointMergeMeter
import TetraStereo.Combinatorics.UniversalMolJointLinearMeter

/-!
# Cost of a single adaptive pair compression

Only the selected branch runs. Code equality charges a coefficient scan.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell HexagonCage.Runtime

def combineM (c d : RootCode) : Meter Fork :=
  (sameM c d).next fun ok =>
    if ok then unitOp ⟨c,.var (),.var ()⟩ else
    (linearM d).next fun
      | some q => unitOp ⟨c,.var (),.rat q⟩
      | none => (linearM c).next fun
        | some q => unitOp ⟨d,.rat q,.var ()⟩
        | none => mergeM c d

def combineCost (c d : RootCode) : ℕ :=
  sameCost c d + (if same c d then 1 else
    linearCost d + (match linear d with
      | some _ => 1
      | none => linearCost c + (match linear c with
        | some _ => 1
        | none => mergeCost c d) + 1) + 1) + 1

@[simp] theorem combineM_out (c d : RootCode) : (combineM c d).out = combine c d := by
  simp only [combineM,Meter.next,sameM_out,linearM_out,combine]
  split
  · rfl
  cases linear d <;> cases linear c <;> simp only [unitOp,mergeM_out]

theorem combineM_steps (c d : RootCode) : (combineM c d).steps = combineCost c d := by
  simp only [combineM,Meter.next,sameM_out,sameM_steps,linearM_out,linearM_steps,combineCost]
  split
  · rfl
  cases linear d <;> cases linear c <;> simp only [unitOp,mergeM_steps]

assert_kernel_only combineM_out
assert_kernel_only combineM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
