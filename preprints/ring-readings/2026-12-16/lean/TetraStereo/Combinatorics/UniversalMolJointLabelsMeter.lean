import TetraStereo.Combinatorics.UniversalMolJointPose
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Arithmetic RAM cost of enumerating all labelled observables

Generate the site indices once. Share the ordered pair list between the
distance labels and the Cartesian square used to form the volume labels.
Charge tagging and copying the first list when appending the two lists.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open HexagonCage.Runtime

private def squareListM {α : Type} (xs : List α) : Meter (List (α × α)) :=
  concatMap xs fun i => emit xs fun j => unitOp (i,j)

private theorem squareListM_out {α : Type} (xs : List α) :
    (squareListM xs).out = xs.product xs := rfl

private theorem squareListM_steps {α : Type} (xs : List α) :
    (squareListM xs).steps = loop xs.length (loop xs.length 1 + xs.length) := by
  simp only [squareListM,concatMap,emit,unitOp,cells_const,List.length_map]

def labelsM (n : ℕ) : Meter (List (Feature n)) :=
  (⟨List.finRange n,loop n 1⟩ : Meter _).next fun atoms =>
    (squareListM atoms).next fun pairs =>
      HexagonCage.Runtime.append (emit pairs fun ij => unitOp (.inl ij : Feature n))
        ((squareListM pairs).next fun quads => emit quads fun q => unitOp (.inr q : Feature n))

def labelsCost (n : ℕ) := 5 * n^4 + 8 * n^2 + 4 * n + 9

@[simp] theorem labelsM_out (n : ℕ) : (labelsM n).out = labels n := by
  simp only [labelsM,Meter.next,HexagonCage.Runtime.append,squareListM_out,emit,unitOp,labels]

theorem labelsM_steps (n : ℕ) : (labelsM n).steps = labelsCost n := by
  have len {α : Type} (xs : List α) :
      (xs.product xs).length = xs.length * xs.length := List.length_product xs xs
  simp only [labelsM,Meter.next,HexagonCage.Runtime.append,squareListM_steps,squareListM_out,
    emit,unitOp,cells_const,List.length_map,len,List.length_finRange,labelsCost,loop]
  ring

assert_kernel_only labelsM_out
assert_kernel_only labelsM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
