import TetraStereo.Combinatorics.UniversalMolJointRatioMeter
import TetraStereo.Combinatorics.UniversalMolJointSheetsSelect
import TetraStereo.Combinatorics.UniversalMeterJoinSyntax
import TetraStereo.Combinatorics.UniversalPotentialMeterRename

/-!
# Arithmetic work of testing a simultaneous probe

The universal condition that a line lies on the graph is independent
of the candidate probe. Its projected expression can be built once,
then referenced from every failure test. Each decision still pays for
every traversal of this shared expression.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Work HexagonCage.Runtime

private def lineArgs : Fin 3 → Expr (Fin 3) := ![.var 2,.var 0 + .var 2 * .var 1,0]

variable (f : Graph) (k : ℕ)

def onLineM : Meter (Formula (Fin 3)) :=
  (renameFM ![0,1] f).next (substFM fun i => unitOp (lineArgs i))

def onLineCost :=
  formulaNodes f + formulaNodes (f.rename (![0,1] : Fin 2 → Fin 3)) + 1

@[simp] theorem onLineM_out : (onLineM f).out = onLine f := by
  simp only [onLineM,Meter.next,renameFM_out,substFM_out,unitOp,lineArgs,onLine]

theorem onLineM_steps : (onLineM f).steps = onLineCost f := by
  have fee (i : Fin 3) : (unitOp (lineArgs i)).steps = 0 + 1 := rfl
  simp only [onLineM,Meter.next,renameFM_out,renameFM_steps,onLineCost,
    substFM_steps (a := fun i => unitOp (lineArgs i)) fee,Nat.mul_zero,Nat.add_zero]

private def inputAt (k : ℕ) : Expr (Fin 3) := .var 0 + .rat k * .var 1

def predictedM : Meter (Expr (Fin 3)) :=
  ((slopeM f k).next (renameEM fun _ => 0)).next (substEM fun _ => unitOp (inputAt k))

def predictedCost :=
  slopeCost f k + exprNodes (slope f k) + 1 +
    exprNodes ((slope f k).rename fun _ => (0 : Fin 3)) + 1

@[simp] theorem predictedM_out : (predictedM f k).out = predicted f k := by
  simp only [predictedM,Meter.next,slopeM_out,renameEM_out,substEM_out,unitOp,inputAt,predicted]

theorem predictedM_steps : (predictedM f k).steps = predictedCost f k := by
  have fee (_ : Fin 3) : (unitOp (inputAt k)).steps = 0 + 1 := rfl
  simp only [predictedM,Meter.next,slopeM_out,slopeM_steps,renameEM_out,renameEM_steps,
    substEM_steps (a := fun _ => unitOp (inputAt k)) fee,Nat.mul_zero,Nat.add_zero,predictedCost]

def lines (f : Graph) : Formula (Fin 3) := (eliminate 2 (onLine f).not).not

def linesM : Meter (Formula (Fin 3)) :=
  (((onLineM f).localOp Formula.not).next (eliminateM 2)).localOp Formula.not

def linesCost := onLineCost f + 1 + stageCost 2 (onLine f).not + 1 + 1

@[simp] theorem linesM_out : (linesM f).out = lines f := by
  simp only [linesM,Meter.localOp,Meter.next,onLineM_out,eliminateM_out,lines]

theorem linesM_steps : (linesM f).steps = linesCost f := by
  simp only [linesM,Meter.localOp,Meter.next,onLineM_steps,onLineM_out,eliminateM_steps,linesCost]

private def mismatchM :=
  (predictedM f k).localOp fun e => (Formula.eq e (.var 1)).not

def failureM := (linesM f).both (mismatchM f k) Formula.and

def failureCost := linesCost f + (predictedCost f k + 1) + 1

@[simp] theorem failureM_out : (failureM f k).out = failure f k := by
  simp only [failureM,mismatchM,Meter.both,Meter.localOp,linesM_out,predictedM_out,lines,failure]

theorem failureM_steps : (failureM f k).steps = failureCost f k := by
  simp only [failureM,mismatchM,Meter.both,Meter.localOp,linesM_steps,predictedM_steps,failureCost]

def accurateM := ((failureM f k).next (decideSatM (List.finRange 3))).localOp Bool.not

def accurateCost := failureCost f k + work (List.finRange 3) (failure f k) + 1 + 1

@[simp] theorem accurateM_out : (accurateM f k).out = accurate f k := by
  simp only [accurateM,Meter.next,Meter.localOp,failureM_out,decideSatM_out,accurate]

theorem accurateM_steps : (accurateM f k).steps = accurateCost f k := by
  simp only [accurateM,Meter.next,Meter.localOp,failureM_out,failureM_steps,
    decideSatM_steps,accurateCost]

/-- Test a probe with the projected formula already in hand. -/
def probeTestM (g : Formula (Fin 3)) :=
  (((mismatchM f k).localOp g.and).next (decideSatM (List.finRange 3))).localOp Bool.not

def probeTestCost :=
  predictedCost f k + 1 + 1 + work (List.finRange 3) (failure f k) + 1 + 1

@[simp] theorem probeTestM_out : (probeTestM f k (lines f)).out = accurate f k := by
  simp only [probeTestM,mismatchM,Meter.next,Meter.localOp,predictedM_out,
    decideSatM_out,accurate,failure,lines]

theorem probeTestM_steps : (probeTestM f k (lines f)).steps = probeTestCost f k := by
  simp only [probeTestM,mismatchM,Meter.next,Meter.localOp,predictedM_steps,predictedM_out,
    decideSatM_steps,probeTestCost,failure,lines]

theorem accurateCost_split : accurateCost f k = linesCost f + probeTestCost f k := by
  simp only [accurateCost,failureCost,probeTestCost,Nat.add_assoc]

assert_kernel_only onLineM_out
assert_kernel_only onLineM_steps
assert_kernel_only predictedM_out
assert_kernel_only predictedM_steps
assert_kernel_only linesM_out
assert_kernel_only linesM_steps
assert_kernel_only failureM_out
assert_kernel_only failureM_steps
assert_kernel_only accurateM_out
assert_kernel_only accurateM_steps
assert_kernel_only probeTestM_out
assert_kernel_only probeTestM_steps
assert_kernel_only accurateCost_split

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
