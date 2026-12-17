import TetraStereo.Combinatorics.UniversalMolJointRenameMeter

/-!
# Counting the classes with the cost of compiling all comparison rows

The varying-distance test runs first. Only the finite branch compiles
the polynomial decoders and processes the group.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage
open Universal.Work HexagonCage.Runtime

variable {n : ℕ} (G : Scheme n) (cs : List (Constraint (Fin n)))

def sectionM : Meter (Formula Unit) :=
  (⟨List.finRange n,loop n 1⟩ : Meter _).next fun is =>
    (((stereoVarsM is).both (stereoCompileM is cs) Prod.mk).both (labelsM n) Prod.mk).next
      fun z => buildM G.moves z.2 z.1.1 z.1.2

def sectionCost :=
  let is := List.finRange n
  loop n 1 + (1 + n * 11 + spreadCompileCost cs is + 1 + labelsCost n + 1 +
    buildCost G.moves (labels n) (coordinates is) (query cs) + 1) + 1

theorem sectionM_out : (sectionM G cs).out = sectionRow G cs := by
  simp only [sectionM,Meter.next,Meter.both,stereoVarsM_out,stereoCompileM_out,labelsM_out]
  exact buildM_out G cs

theorem sectionM_steps : (sectionM G cs).steps = sectionCost G cs := by
  simp only [sectionM,Meter.next,Meter.both,stereoVarsM_out,stereoCompileM_out,labelsM_out,
    stereoVarsM_steps,spreadCompile_steps,labelsM_steps,buildM_steps,List.length_finRange,
    sectionCost,query]

def censusM : Meter (Option ℕ) :=
  (spreadM cs).next fun
    | some _ => unitOp none
    | none => (sectionM G cs).next Sheets.scalarCountM

def censusCost :=
  spreadCost cs + (match spread cs with
    | some _ => 1
    | none => sectionCost G cs + Sheets.scalarCountCost (sectionRow G cs) + 1) + 1

theorem censusM_out : (censusM G cs).out = census G cs := by
  simp only [censusM,Meter.next,spreadM_out,census]
  cases spread cs <;> simp only [unitOp,sectionM_out,Sheets.scalarCountM_out]

theorem censusM_steps : (censusM G cs).steps = censusCost G cs := by
  simp only [censusM,Meter.next,spreadM_steps,spreadM_out,censusCost]
  cases spread cs <;> simp only [unitOp,sectionM_steps,sectionM_out,Sheets.scalarCountM_steps]

theorem censusM_exact (k : ℕ) :
    (censusM G cs).out = some k ↔ Representatives G k (Realizes cs) := by
  rw [censusM_out,census_exact]

theorem censusM_infinite :
    (censusM G cs).out = none ↔ ¬ Covered G (Realizes cs) := by
  rw [censusM_out,census_none]

theorem censusM_trivial : (censusM (trivial n) cs).out = count cs := by
  rw [censusM_out]
  cases h : count cs with
  | none => rw [census_none,covered_iff,← count_none_iff,h]
  | some k =>
    rw [census_exact,Representatives]
    simpa only [related_trivial] using (count_exact cs k).mp h

assert_kernel_only sectionM_out
assert_kernel_only sectionM_steps
assert_kernel_only censusM_out
assert_kernel_only censusM_steps
assert_kernel_only censusM_exact
assert_kernel_only censusM_infinite
assert_kernel_only censusM_trivial
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
