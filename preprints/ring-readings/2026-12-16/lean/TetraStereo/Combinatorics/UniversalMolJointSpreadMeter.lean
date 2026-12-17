import TetraStereo.Combinatorics.UniversalMolJointSpread
import TetraStereo.Combinatorics.UniversalMolJointCountScanMeter
import TetraStereo.Combinatorics.UniversalMeterStereo

/-!
# Cost of selecting a varying squared distance

Compile the common spatial request once and prepare the ordered pairs.
Construct the fixed-size squared-distance expression for each visited
pair and stop as soon as a marginal has interior. The cost includes
both symbolic projection and the interval decision on every visited pair.
This is an arithmetic RAM model, with exact rationals as words.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal Universal.Work HexagonCage.Runtime HexagonStrip HexagonCage
open Sheets

variable {n : ℕ}

private def pairList (xs : List (Fin n)) : Meter (List (Pair n)) :=
  concatMap xs fun i => emit xs fun j => unitOp (i,j)

private theorem pairList_out (xs : List (Fin n)) : (pairList xs).out = xs.product xs := rfl

private theorem pairList_steps (xs : List (Fin n)) :
    (pairList xs).steps = loop xs.length (loop xs.length 1 + xs.length) := by
  simp only [pairList,concatMap,emit,unitOp,cells_const,List.length_map]

variable (xs : List (Coord (Fin n))) (f : Formula (Coord (Fin n)))

private def scanM : List (Pair n) → Meter (Option (Pair n))
  | [] => unitOp none
  | ij :: tail =>
    (((unitOp (feature (.inl ij))).next (marginalM xs f)).next wideM).next fun wide =>
      if wide then unitOp (some ij) else scanM tail

def spreadScanCost : List (Pair n) → ℕ
  | [] => 1
  | ij :: tail =>
    let v := feature (.inl ij)
    let g := marginal xs f v
    1 + marginalCost xs f v + 1 + wideCost g + 1 +
      (if Choice.wide g then 1 else spreadScanCost tail) + 1

private theorem scanM_out (ps : List (Pair n)) :
    (scanM xs f ps).out = ps.find? fun ij => Choice.wide (marginal xs f (feature (.inl ij))) := by
  induction ps with
  | nil => rfl
  | cons ij tail ih =>
    cases h : Choice.wide (marginal xs f (feature (.inl ij))) <;>
      simp [scanM,Meter.next,unitOp,h,ih]

private theorem scanM_steps (ps : List (Pair n)) :
    (scanM xs f ps).steps = spreadScanCost xs f ps := by
  induction ps with
  | nil => rfl
  | cons ij tail ih =>
    cases h : Choice.wide (marginal xs f (feature (.inl ij))) <;>
      simp only [scanM,Meter.next,unitOp,marginalM_out,marginalM_steps,wideM_out,wideM_steps,
        h,ih,spreadScanCost,Bool.false_eq_true,if_false,if_true]

variable (cs : List (Constraint (Fin n)))

def spreadM : Meter (Option (Pair n)) :=
  (⟨List.finRange n,loop n 1⟩ : Meter _).next fun atoms =>
    (stereoVarsM atoms).next fun names =>
      (stereoCompileM atoms cs).next fun row =>
        (pairList atoms).next (scanM names row)

private def templateCost : Constraint (Fin n) → ℕ
  | .disjoint .. => 116
  | _ => 1

private theorem template_steps (c : Constraint (Fin n)) :
    (constraintM c).steps = templateCost c := by
  cases c <;> simp [constraintM,templateCost,unitOp,Meter.localOp,contactM_steps]

def spreadCompileCost (atoms : List (Fin n)) :=
  cells atoms (fun i => loop atoms.length 1 +
    loop (atoms.filter fun j => decide (i ≠ j)).length 8 + 1) + cells cs templateCost + 1

theorem spreadCompile_steps (atoms : List (Fin n)) :
    (stereoCompileM atoms cs).steps = spreadCompileCost cs atoms := by
  simp only [stereoCompileM,Meter.both,pairListM,allListM,select,Meter.next,unitOp,vecEqM,
    Meter.localOp,cells_const,template_steps,spreadCompileCost]
  rfl

def spreadCost :=
  let atoms := List.finRange n
  loop n 1 + (1 + n * 11 + (spreadCompileCost cs atoms +
    (loop n (loop n 1 + n) +
      spreadScanCost (coordinates atoms) (query cs) (atoms.product atoms) + 1) + 1) + 1) + 1

@[simp] theorem spreadM_out : (spreadM cs).out = spread cs := by
  simp only [spreadM,Meter.next,stereoVarsM_out,stereoCompileM_out,pairList_out,scanM_out,
    spread,rangeOf,query]

theorem spreadM_steps : (spreadM cs).steps = spreadCost cs := by
  simp only [spreadM,Meter.next,stereoVarsM_steps,stereoVarsM_out,stereoCompileM_out,
    pairList_out,pairList_steps,scanM_steps,List.length_finRange,spreadCost,query,
    spreadCompile_steps]

assert_kernel_only spreadCompile_steps
assert_kernel_only spreadM_out
assert_kernel_only spreadM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
