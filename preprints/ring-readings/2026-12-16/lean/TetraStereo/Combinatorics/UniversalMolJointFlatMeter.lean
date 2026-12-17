import TetraStereo.Combinatorics.UniversalMolJointFlat
import TetraStereo.Combinatorics.UniversalMolJointIndexSearch
import TetraStereo.Combinatorics.UniversalMolJointShadowMeter
import TetraStereo.Combinatorics.UniversalMolJointPackMeter

/-!
# Arithmetic work of folding a finite joint image

The implementation keeps an explicit decoder list. It constructs
each two-observation graph once at a fold step, charges the full
choice of index, then recomputes the slope at the selected index.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Cell HexagonCage.Runtime

open Universal.Work
variable {I J : Type}

def pushM (a : Flat I J) (j : J) (v : Expr I) (k : ℕ) (y : Line.Scalar) : Meter (Flat I J) :=
  let x := Expr.var () - Expr.rat k * y
  (emit a.terms (liftPairM x)).localOp fun ts => ⟨a.probe + Expr.rat k * v,(j,y)::ts⟩

def pushCost (a : Flat I J) := cells a.terms (fun e => exprNodes e.2 + 1) + 1

@[simp] theorem pushM_out (a : Flat I J) (j : J) (v : Expr I) (k : ℕ) (y : Line.Scalar) :
    (pushM a j v k y).out = push a j v k y := by
  simp only [pushM,emit,Meter.localOp,liftPairM_out,push]

theorem pushM_steps (a : Flat I J) (j : J) (v : Expr I) (k : ℕ) (y : Line.Scalar) :
    (pushM a j v k y).steps = pushCost a := by
  simp only [pushM,emit,Meter.localOp,liftPairM_steps,pushCost]

variable [DecidableEq I] (xs : List I) (f : Formula I) (u : J → Expr I)

def flattenM : List J → Meter (Flat I J)
  | [] => unitOp ⟨0,[]⟩
  | j::js => (flattenM js).next fun a =>
    (unitOp (u j)).next fun v =>
    (shadowM xs f a.probe v).next fun g =>
    (indexM g).next fun k => (slopeM g k).next (pushM a j v k)

def flattenCost : List J → ℕ
  | [] => 1
  | j::js =>
    let a := flatten xs f u js
    let g := shadow xs f a.probe (u j)
    flattenCost js + (1 + (shadowCost xs f a.probe (u j) +
      (indexCost g + (slopeCost g (index g) + pushCost a + 1) + 1) + 1) + 1) + 1

@[simp] theorem flattenM_out (js : List J) :
    (flattenM xs f u js).out = flatten xs f u js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [flattenM,Meter.next,unitOp,ih,shadowM_out,indexM_out,slopeM_out,pushM_out,flatten]

theorem flattenM_steps (js : List J) :
    (flattenM xs f u js).steps = flattenCost xs f u js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [flattenM,Meter.next,unitOp,ih,flattenM_out,shadowM_out,indexM_out,shadowM_steps,
      indexM_steps,slopeM_steps,pushM_steps,flattenCost]

assert_kernel_only pushM_out
assert_kernel_only pushM_steps
assert_kernel_only flattenM_out
assert_kernel_only flattenM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
