import TetraStereo.Combinatorics.UniversalMolJointRenameCount
import TetraStereo.Combinatorics.UniversalMolJointSolveMeter

/-!
# Arithmetic work of the finite symmetry reduction

The input move list consists of indexed tables. A lookup of a site
or a decoder reference takes constant work. Both expression traversals
are fully charged even when a move fixes a feature.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage
open Universal.Work HexagonCage.Runtime

variable {n : ℕ} (gs : List (Fin n → Fin n)) (js : List (Feature n))
    (s : Formula Unit) (d : Feature n → Scalar)

def compareM : Meter (Formula (Fin 2)) :=
  anyListM gs fun g => allListM js fun j =>
    ((unitOp (d j)).next (renameEM fun _ => 0)).both
      ((unitOp (d (act g j))).next (renameEM fun _ => 1)) Formula.eq

def compareCost :=
  cells gs fun g => cells js fun j =>
    1 + exprNodes (d j) + 1 + (1 + exprNodes (d (act g j)) + 1) + 1

def lowerM : Meter (Formula (Fin 2)) :=
  (renameFM (fun _ => 1) s).both
    ((unitOp (Formula.lt (.var 1) (.var 0))).both (compareM gs js d) Formula.and) Formula.and

def lowerCost := formulaNodes s + (1 + compareCost gs js d + 1) + 1

def keepM : Meter (Formula Unit) :=
  (((lowerM gs js s d).next (eliminateM 1)).next
    (renameFM fun _ => ())).localOp fun f => .and s f.not

def keepCost :=
  let f := lower gs js s d
  lowerCost gs js s d + stageCost 1 f + 1 + formulaNodes (eliminate 1 f) + 1 + 1

theorem lowerM_out : (lowerM gs js s d).out = lower gs js s d := by
  simp only [lowerM,Meter.both,renameFM_out,unitOp,compareM,allListM,anyListM,Meter.next,
    renameEM_out,lower,compareRow]

theorem lowerM_steps : (lowerM gs js s d).steps = lowerCost gs js s d := by
  simp only [lowerM,Meter.both,renameFM_steps,unitOp,compareM,allListM,anyListM,Meter.next,
    renameEM_steps,lowerCost,compareCost]

theorem keepM_out : (keepM gs js s d).out = keep gs js s d := by
  simp only [keepM,Meter.localOp,Meter.next,lowerM_out,eliminateM_out,renameFM_out,keep]

theorem keepM_steps : (keepM gs js s d).steps = keepCost gs js s d := by
  simp only [keepM,Meter.localOp,Meter.next,lowerM_out,eliminateM_out,renameFM_steps,
    lowerM_steps,eliminateM_steps,keepCost]

assert_kernel_only lowerM_out
assert_kernel_only lowerM_steps
assert_kernel_only keepM_out
assert_kernel_only keepM_steps

variable (xs : List (Names n)) (f : Formula (Names n))

def buildM :=
  (Sheets.flattenM xs f feature js).next fun a =>
    (((Sheets.shadowM xs f a.probe 0).next fun g => atIndexM g 0).both
      (tableM a.terms) Prod.mk).next fun b => keepM gs js b.1 b.2

def buildCost :=
  let a := Sheets.flatten xs f feature js
  let g := Sheets.shadow xs f a.probe 0
  Sheets.flattenCost xs f feature js + ((Sheets.shadowCost xs f a.probe 0 +
    atIndexCost g 0 + 1 + tableCost n js.length + 1) +
      keepCost gs js (atIndex g 0) (lookup a.terms) + 1) + 1

theorem buildM_steps : (buildM gs js xs f).steps = buildCost gs js xs f := by
  simp only [buildM,Meter.next,Meter.both,Sheets.flattenM_out,Sheets.flattenM_steps,
    Sheets.shadowM_out,Sheets.shadowM_steps,atIndexM_out,atIndexM_steps,tableM_out,tableM_steps,
    keepM_steps,Sheets.flatten_length,buildCost]

variable (G : Scheme n) (cs : List (Constraint (Fin n)))

theorem buildM_out : (buildM G.moves (labels n) (coordinates (List.finRange n))
    (query cs)).out = sectionRow G cs := by
  simp only [buildM,Meter.next,Meter.both,Sheets.flattenM_out,Sheets.shadowM_out,
    atIndexM_out,tableM_out,Sheets.flatten_probe,Sheets.flatten_lookup,keepM_out]
  rfl

assert_kernel_only buildM_steps
assert_kernel_only buildM_out

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
