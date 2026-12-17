import TetraStereo.Combinatorics.UniversalMolJointSheetsShadow
import TetraStereo.Combinatorics.UniversalPotentialMeterRename

/-!
# Arithmetic RAM cost of a two-observation shadow

Build the graph in two fresh variables and eliminate only the original
names. Both expression renamings and both formula renamings are charged.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Work HexagonCage.Runtime

variable {I : Type} [DecidableEq I] (xs : List I) (f : Formula I) (u v : Expr I)

def shadowM : Meter Graph :=
  let names : Meter (List (Fin 2 ⊕ I)) := emit xs fun i => unitOp (.inr i)
  let line : Meter (Expr (Fin 2 ⊕ I)) := (renameEM Sum.inr u).both
    ((unitOp (.var (.inl 0) : Expr (Fin 2 ⊕ I))).both (renameEM Sum.inr v) (· * ·)) (· + ·)
  let row : Meter (Formula (Fin 2 ⊕ I)) := (renameFM Sum.inr f).both
    ((unitOp (.var (.inl 1) : Expr (Fin 2 ⊕ I))).both line Formula.eq) Formula.and
  (names.next fun ns => row.next (projectM ns)).next (renameFM (Sum.elim id fun _ => 0))

def shadowCost :=
  let names : List (Fin 2 ⊕ I) := xs.map Sum.inr
  let line := exprNodes u + (1 + exprNodes v + 1) + 1
  let row := scan f u v
  loop xs.length 1 + (formulaNodes f + (1 + line + 1) + 1 + stages names row + 1) +
    1 + formulaNodes (project names row) + 1

@[simp] theorem shadowM_out : (shadowM xs f u v).out = shadow xs f u v := by
  simp only [shadowM,emit,unitOp,Meter.both,Meter.next,renameFM_out,
    renameEM_out,projectM_out,shadow,scan]

theorem shadowM_steps : (shadowM xs f u v).steps = shadowCost xs f u v := by
  simp only [shadowM,emit,unitOp,Meter.both,Meter.next,renameFM_out,
    renameEM_out,projectM_out,renameFM_steps,renameEM_steps,projectM_steps,cells_const,
    shadowCost,scan]

assert_kernel_only shadowM_out
assert_kernel_only shadowM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
