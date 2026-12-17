import TetraStereo.Combinatorics.UniversalMolJointBookMeter
import TetraStereo.Combinatorics.UniversalMolJointSpreadMeter
import TetraStereo.Combinatorics.UniversalMolJointLabelsMeter

/-!
# Cost and meaning of the complete labelled-pose classification

The infinite case stops with a varying pair. The finite case
prepares the spatial formula again, builds a common word and returns
the accepted ranks. Empty rank lists are permitted. The cost of
counting includes one explicit traversal of the returned rank list.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal Universal.Cell HexagonCage.Runtime Universal.Work

variable {n : ℕ} (cs : List (Constraint (Fin n)))

def bookM : Meter (Book n) :=
  (⟨List.finRange n,loop n 1⟩ : Meter _).next fun is =>
    (((stereoVarsM is).both (stereoCompileM is cs) Prod.mk).both (labelsM n) Prod.mk).next
      fun z => renderM is z.1.1 z.1.2 z.2

def bookCost :=
  let is := List.finRange n
  loop n 1 + (1 + n * 11 + spreadCompileCost cs is + 1 + labelsCost n + 1 +
    renderCost is (coordinates is) (query cs) (labels n) + 1) + 1

@[simp] theorem bookM_out : (bookM cs).out = book cs := by
  simp only [bookM,Meter.next,Meter.both,stereoVarsM_out,stereoCompileM_out,labelsM_out]
  exact renderM_out cs

theorem bookM_steps : (bookM cs).steps = bookCost cs := by
  simp only [bookM,Meter.next,Meter.both,stereoVarsM_out,stereoCompileM_out,labelsM_out,
    stereoVarsM_steps,spreadCompile_steps,labelsM_steps,renderM_steps,List.length_finRange,
    bookCost,query]

def solveM : Meter (Pair n ⊕ Book n) :=
  (spreadM cs).next fun
    | some ij => unitOp (.inl ij)
    | none => (bookM cs).localOp Sum.inr

def solveCost :=
  spreadCost cs + (match spread cs with
    | some _ => 1
    | none => bookCost cs + 1) + 1

@[simp] theorem solveM_out : (solveM cs).out = solve cs := by
  simp only [solveM,Meter.next,spreadM_out,solve]
  cases spread cs <;> simp only [unitOp,Meter.localOp,bookM_out]

theorem solveM_steps : (solveM cs).steps = solveCost cs := by
  simp only [solveM,Meter.next,spreadM_out,spreadM_steps,solveCost]
  cases spread cs <;> simp only [unitOp,Meter.localOp,bookM_steps]

theorem solveM_spec :
    (solveM cs).steps = solveCost cs ∧
    match (solveM cs).out with
    | .inr b => b.Complete cs ∧ count cs = some b.ranks.length
    | .inl ij => count cs = none ∧ ij.1 ≠ ij.2 ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ t ∈ Set.Ioo a b,
        (∃ p, Realizes cs p ∧ t = Moment.sqTable p ij.1 ij.2) ∧
        ((∃ q, Moment.Replays cs q ∧ t = Moment.sqTable q ij.1 ij.2) ↔ IsAlgebraic ℚ t) := by
  rw [solveM_out]
  refine ⟨solveM_steps cs,?_⟩
  cases e : solve cs with
  | inl ij => exact solve_pair cs e
  | inr b => exact solve_book cs e

def countM : Meter (Option ℕ) :=
  (solveM cs).next fun
    | .inl _ => unitOp none
    | .inr b => ⟨some b.ranks.length,b.ranks.length + 1⟩

theorem countM_spec :
    (countM cs).out = count cs ∧ (countM cs).steps = solveCost cs + (count cs).getD 0 + 2 := by
  simp only [countM,Meter.next,solveM_out,solveM_steps]
  cases e : solve cs with
  | inl ij => rw [(solve_pair cs e).1]; simp [unitOp]
  | inr b => rw [(solve_book cs e).2]; simp [Nat.add_assoc]

assert_kernel_only bookM_out
assert_kernel_only bookM_steps
assert_kernel_only solveM_out
assert_kernel_only solveM_steps
assert_kernel_only solveM_spec
assert_kernel_only countM_spec
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
