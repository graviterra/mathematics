import TetraStereo.Combinatorics.UniversalMolJointMerge
import TetraStereo.Combinatorics.UniversalMolJointGraphMeter
import TetraStereo.Combinatorics.UniversalMolJointPickMeter
import TetraStereo.Combinatorics.UniversalMolJointInverseMeter

/-!
# Cost of constructing a pair of polynomial decoders

The final straight-line expression shares the slope between outputs.
Each later syntax walk pays for every occurrence.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell HexagonCage.Runtime

open Universal.Work

def freezeM (b : ℕ) (e : Plane) : Meter Scalar :=
  (substEM (fun i => unitOp (fixed b i)) e).next (renameEM (fun _ => ()))

def freezeCost (b : ℕ) (e : Plane) :=
  exprNodes e + exprNodes (Join.substE (fixed b) e) + 1

@[simp] theorem freezeM_out (b : ℕ) (e : Plane) : (freezeM b e).out = freeze b e := by
  simp only [freezeM,Meter.next,substEM_out,renameEM_out,unitOp,freeze]

theorem freezeM_steps (b : ℕ) (e : Plane) : (freezeM b e).steps = freezeCost b e := by
  have fee (i : Fin 2) : (unitOp (fixed b i)).steps = 0+1 := rfl
  simp only [freezeM,Meter.next,substEM_out,substEM_steps (a := fun i => unitOp (fixed b i)) fee,
    Nat.mul_zero,Nat.add_zero,renameEM_steps,freezeCost]
  rfl

def partialM (j : Fin 2) (p : Probe) :=
  (diffAtM j p.1).next (freezeM p.2)

def partialCost (j : Fin 2) (p : Probe) :=
  diffAtCost j p.1 + freezeCost p.2 (diffAt j p.1) + 1

def splitAtM (f : Formula (Fin 2)) (p : Probe) :=
  (pinAtM f p.2).next fun c =>
    (partialM 0 p).both ((partialM 1 p).next (inverseM c)) (back c p.2)

def splitAtCost (f : Formula (Fin 2)) (p : Probe) :=
  pinAtCost f p.2 + (partialCost 0 p + (partialCost 1 p +
    inverseCost (pinAt f p.2) (freeze p.2 (diffAt 1 p.1)) + 1) + 1) + 1

@[simp] theorem splitAtM_out (f : Formula (Fin 2)) (p : Probe) :
    (splitAtM f p).out = splitAt f p := by
  simp only [splitAtM,partialM,Meter.next,Meter.both,pinAtM_out,diffAtM_out,freezeM_out,
    inverseM_out,splitAt]

theorem splitAtM_steps (f : Formula (Fin 2)) (p : Probe) :
    (splitAtM f p).steps = splitAtCost f p := by
  simp only [splitAtM,partialM,Meter.next,Meter.both,pinAtM_out,diffAtM_out,freezeM_out,
    pinAtM_steps,diffAtM_steps,freezeM_steps,inverseM_steps,splitAtCost,partialCost]

def mergeM (c d : RootCode) : Meter Fork :=
  (graphM c d).next fun f => (pickM f).next (splitAtM f)

def mergeCost (c d : RootCode) :=
  graphCost c d + (pickCost (graph c d) + splitAtCost (graph c d) (pick (graph c d)) + 1) + 1

@[simp] theorem mergeM_out (c d : RootCode) : (mergeM c d).out = merge c d := by
  simp only [mergeM,Meter.next,graphM_out,pickM_out,splitAtM_out,merge]

theorem mergeM_steps (c d : RootCode) : (mergeM c d).steps = mergeCost c d := by
  simp only [mergeM,Meter.next,graphM_out,pickM_out,graphM_steps,pickM_steps,splitAtM_steps,
    mergeCost]

assert_kernel_only freezeM_out
assert_kernel_only freezeM_steps
assert_kernel_only splitAtM_out
assert_kernel_only splitAtM_steps
assert_kernel_only mergeM_out
assert_kernel_only mergeM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
