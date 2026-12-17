import TetraStereo.Combinatorics.UniversalMolJointRenameRun
import TetraStereo.Combinatorics.UniversalMolJointRenameGraphSource
import TetraStereo.Combinatorics.UniversalMolJointSourceSpec

/-!
# A text counter modulo constitutional automorphisms and proper motions

Reject unsupported inputs before solving. A varying labelled distance
certifies an infinite count for every finite group, so this branch
skips the automorphism search. No invariance of the plan is assumed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage
open OneCenter HexagonCage.Runtime Lens.Intake.Admit
open MolQuery (Cert expanded PointMap Rows)
open MolMirror.Port.Flux (expandM expandM_out expandM_steps expandCost)
open Source (Answer report rows? Admitted)

variable (m : RawMolecule)

def finishM : Option (Rows m) → Meter Answer
  | none => unitOp .unsupported
  | some cs => (spreadM cs).next fun
    | some _ => unitOp .infinite
    | none => (constitutionM m).next fun G =>
        ((sectionM G cs).next Sheets.scalarCountM).localOp report

def finishCost : Option (Rows m) → ℕ
  | none => 1
  | some cs =>
    spreadCost cs + (match spread cs with
      | some _ => 1
      | none => constitutionCost m.atomCount m.bonds.length +
        (sectionCost (constitution m) cs +
          Sheets.scalarCountCost (sectionRow (constitution m) cs) + 1 + 1) + 1) + 1

theorem finishM_out (cs : Rows m) :
    (finishM m (some cs)).out = report (census (constitution m) cs) := by
  simp only [finishM,Meter.next,spreadM_out,census]
  cases spread cs <;> simp only [unitOp,constitutionM_out,Meter.localOp,
    sectionM_out,Sheets.scalarCountM_out,report]

theorem finishM_steps (s : Option (Rows m)) : (finishM m s).steps ≤ finishCost m s := by
  cases s with
  | none => exact le_rfl
  | some cs =>
    simp only [finishM,Meter.next,spreadM_steps,spreadM_out,finishCost]
    cases spread cs with
    | some ij => exact le_rfl
    | none =>
      simp only [constitutionM_out,Meter.localOp,sectionM_steps,
        sectionM_out,Sheets.scalarCountM_steps]
      gcongr
      exact constitutionM_steps m

variable (d : Plan) (strict : Bool)

def molM : Meter Answer :=
  (Meter.mk (d.attach m.atomCount) (m.atoms.length+2)).next fun
    | none => unitOp .wrongSize
    | some extra => (MolDirection.buildM m d.law 1 extra strict).next (finishM m)

def molCost :=
  m.atoms.length + 2 + (match d.attach m.atomCount with
    | none => 1
    | some _ => MolDirection.buildCost m.atomCount m.bonds.length
        (MolGuard.edges m).length 1 strict + finishCost m (rows? d strict m) + 1) + 1

theorem molM_out : (molM m d strict).out =
    if (d.attach m.atomCount).isSome then (finishM m (rows? d strict m)).out
    else .wrongSize := by
  simp only [molM,Meter.next,rows?,Plan.policy]
  cases d.attach m.atomCount <;> simp [unitOp,MolDirection.build_out]

theorem molM_steps : (molM m d strict).steps ≤ molCost m d strict := by
  simp only [molM,Meter.next,molCost,rows?,Plan.policy]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  cases d.attach m.atomCount with
  | none => exact le_rfl
  | some cs =>
    simp only [MolDirection.build_out,Option.getD_some]
    exact Nat.add_le_add_right (Nat.add_le_add (MolDirection.build_steps _ _ _ _ _)
      (finishM_steps _ _)) _

def runM (src : String) : Meter Answer :=
  (compactM src).next fun
  | .error e => unitOp (.inputError e)
  | .ok g => (MolMirror.Port.Flux.Hydrogen.rawM g).next (fun a => molM a d strict)

def cost (src : String) :=
  compactCost src.toList.length + (match parseAndNormalizeOpenSMILESCertified src with
    | .error _ => 1
    | .ok c => expandCost c.result.parsed.atomCount c.result.parsed.bonds.length +
        molCost (expanded c) d strict + 1) + 1

theorem runM_steps (src : String) :
    (runM d strict src).steps ≤ cost d strict src := by
  simp only [runM,cost,Meter.next,compactM_out]
  refine Nat.add_le_add_right (Nat.add_le_add (compactM_steps src) ?_) _
  cases parseAndNormalizeOpenSMILESCertified src with
  | error e => exact le_rfl
  | ok c =>
    change (expandM c).steps + (molM (expandM c).out d strict).steps + 1 ≤ _
    rw [expandM_out]
    exact Nat.add_le_add_right (Nat.add_le_add (expandM_steps c) (molM_steps _ d strict)) _

theorem runM_out (src : String) : (runM d strict src).out =
    match parseAndNormalizeOpenSMILESCertified src with
    | .error e => .inputError e
    | .ok c => (molM (expanded c) d strict).out := by
  simp only [runM,Meter.next,compactM_out]
  cases parseAndNormalizeOpenSMILESCertified src with
  | error e => rfl
  | ok c =>
    change (molM (expandM c).out d strict).out = _
    rw [expandM_out]

assert_kernel_only finishM_out
assert_kernel_only finishM_steps
assert_kernel_only molM_out
assert_kernel_only molM_steps
assert_kernel_only runM_out
assert_kernel_only runM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
