import TetraStereo.Combinatorics.UniversalMolJointCount
import TetraStereo.Combinatorics.UniversalMolJointCountMeter
import TetraStereo.Combinatorics.UniversalPotentialMeterRename

/-!
# Arithmetic RAM cost of the marginal finiteness scan

Charge fixed-size name operations and access to expression references
at unit cost. The scan stops at the first observation that attains an
open interval. In particular, this decision needs no scalar packing.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Work HexagonCage.Runtime

variable {I J : Type} [DecidableEq I] (xs : List I) (f : Formula I) (v : Expr I)

def marginalM : Meter (Formula Unit) :=
  let names : Meter (List (Unit ⊕ I)) := emit xs fun i => unitOp (.inr i)
  let row : Meter (Formula (Unit ⊕ I)) :=
    (renameFM Sum.inr f).both ((unitOp (.var (.inl ()) : Expr (Unit ⊕ I))).both
      (renameEM Sum.inr v) Formula.eq) Formula.and
  (names.next fun ns => row.next (projectM ns)).next (renameFM (fun _ => ()))

def marginalCost :=
  let names : List (Unit ⊕ I) := xs.map Sum.inr
  let row : Formula (Unit ⊕ I) :=
    .and (f.rename Sum.inr) (.eq (.var (.inl ())) (v.rename Sum.inr))
  loop xs.length 1 + (formulaNodes f + (1 + exprNodes v + 1) + 1 + stages names row + 1) +
    1 + formulaNodes (project names row) + 1

@[simp] theorem marginalM_out : (marginalM xs f v).out = marginal xs f v := by
  simp only [marginalM,emit,unitOp,Meter.both,Meter.next,renameFM_out,
    renameEM_out,projectM_out,marginal]

theorem marginalM_steps : (marginalM xs f v).steps = marginalCost xs f v := by
  simp only [marginalM,emit,unitOp,Meter.both,Meter.next,renameFM_out,
    renameEM_out,projectM_out,renameFM_steps,renameEM_steps,projectM_steps,cells_const,
    marginalCost]

variable (u : J → Expr I)

def finiteScanM : List J → Meter Bool
  | [] => unitOp true
  | j::js => ((marginalM xs f (u j)).next wideM).next fun wide =>
    if wide then unitOp false else finiteScanM js

def finiteScanCost : List J → ℕ
  | [] => 1
  | j::js =>
    let g := marginal xs f (u j)
    marginalCost xs f (u j) + wideCost g + 1 +
      (if Choice.wide g then 1 else finiteScanCost js) + 1

@[simp] theorem finiteScanM_out (js : List J) :
    (finiteScanM xs f u js).out = finiteScan xs f u js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    cases h : Choice.wide (marginal xs f (u j)) <;>
      simp [finiteScanM,Meter.next,unitOp,h,ih,finiteScan]

theorem finiteScanM_steps (js : List J) :
    (finiteScanM xs f u js).steps = finiteScanCost xs f u js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    cases h : Choice.wide (marginal xs f (u j)) <;>
      simp only [finiteScanM,Meter.next,marginalM_out,marginalM_steps,wideM_out,
        wideM_steps,unitOp,h,ih,finiteScanCost,Bool.false_eq_true,if_false,if_true]

theorem finiteScanM_spec [DecidableEq J] (js : List J)
    (full : ∀ i, i ∈ xs) (all : ∀ j, j ∈ js) :
    ((finiteScanM xs f u js).out = true ↔ (observations f u).Finite) ∧
      (finiteScanM xs f u js).steps = finiteScanCost xs f u js := by
  rw [finiteScanM_out,finiteScan_iff xs f u js full all,finiteScanM_steps]
  exact ⟨Iff.rfl,rfl⟩

assert_kernel_only marginalM_out
assert_kernel_only marginalM_steps
assert_kernel_only finiteScanM_out
assert_kernel_only finiteScanM_steps
assert_kernel_only finiteScanM_spec

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
