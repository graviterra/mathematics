import TetraStereo.Combinatorics.UniversalMolJointEnvelope
import TetraStereo.Combinatorics.UniversalMolJointSlope
import TetraStereo.Combinatorics.UniversalMeterRows

/-!
# Metered extraction of comparison atoms and partial derivatives

Products retain existing factors by reference. As in the scalar
derivative tower, each degree test pays for traversing its operand.
The product rule pays for both new product nodes and the addition
only when both operands have positive formal degree.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Work HexagonCage.Runtime

def candidatesM : Formula (Fin 2) → Meter (List Plane)
  | .top | .bot => unitOp []
  | .lt a b | .le a b | .eq a b => (unitOp (a-b)).localOp (fun e => [e])
  | .and f g | .or f g => append (candidatesM f) (candidatesM g)
  | .not f => (candidatesM f).localOp id

def candidatesCost : Formula (Fin 2) → ℕ
  | .top | .bot => 1
  | .lt .. | .le .. | .eq .. => 2
  | .and f g | .or f g => candidatesCost f + candidatesCost g + (candidates f).length + 1
  | .not f => candidatesCost f + 1

@[simp] theorem candidatesM_out (f : Formula (Fin 2)) :
    (candidatesM f).out = candidates f := by
  induction f <;> simp_all only [candidatesM,candidates,unitOp,Meter.localOp,append,id]

theorem candidatesM_steps (f : Formula (Fin 2)) :
    (candidatesM f).steps = candidatesCost f := by
  induction f <;> simp_all only [candidatesM,candidatesCost,unitOp,Meter.localOp,
    append,candidatesM_out]

def planeDegreeM : Plane → Meter ℕ
  | .var _ => unitOp 1
  | .rat _ => unitOp 0
  | .add a b | .sub a b => (planeDegreeM a).both (planeDegreeM b) max
  | .mul a b => (planeDegreeM a).both (planeDegreeM b) (· + ·)

@[simp] theorem planeDegreeM_out (e : Plane) :
    (planeDegreeM e).out = e.degree := by
  induction e <;> simp_all only [planeDegreeM,Expr.degree,unitOp,Meter.both]

theorem planeDegreeM_steps (e : Plane) : (planeDegreeM e).steps = exprNodes e := by
  induction e <;> simp_all only [planeDegreeM,exprNodes,unitOp,Meter.both]

def diffAtM (j : Fin 2) : Plane → Meter Plane
  | .var i => unitOp (if i = j then 1 else 0)
  | .rat _ => unitOp 0
  | .add a b => (diffAtM j a).both (diffAtM j b) Expr.add
  | .sub a b => (diffAtM j a).both (diffAtM j b) Expr.sub
  | .mul a b =>
    (planeDegreeM a).next fun da =>
      if da = 0 then (diffAtM j b).localOp (Expr.mul a)
      else (planeDegreeM b).next fun db =>
        if db = 0 then (diffAtM j a).localOp (fun d => Expr.mul d b)
        else ((diffAtM j a).localOp (fun d => Expr.mul d b)).both
          ((diffAtM j b).localOp (Expr.mul a)) Expr.add

def diffAtCost (j : Fin 2) : Plane → ℕ
  | .var _ | .rat _ => 1
  | .add a b | .sub a b => diffAtCost j a + diffAtCost j b + 1
  | .mul a b =>
    exprNodes a +
      (if a.degree = 0 then diffAtCost j b + 1
       else exprNodes b +
         (if b.degree = 0 then diffAtCost j a + 1
          else diffAtCost j a + 1 + (diffAtCost j b + 1) + 1) + 1) + 1

@[simp] theorem diffAtM_out (j : Fin 2) (e : Plane) :
    (diffAtM j e).out = diffAt j e := by
  induction e with
  | var | rat => rfl
  | add | sub => simp_all only [diffAtM,diffAt,Meter.both]
  | mul a b ha hb =>
    simp only [diffAtM,diffAt,Meter.next,planeDegreeM_out]
    split_ifs <;> simp only [Meter.localOp,Meter.both,ha,hb]

theorem diffAtM_steps (j : Fin 2) (e : Plane) :
    (diffAtM j e).steps = diffAtCost j e := by
  induction e with
  | var | rat => rfl
  | add | sub => simp_all only [diffAtM,diffAtCost,Meter.both]
  | mul a b ha hb =>
    simp only [diffAtM,diffAtCost,Meter.next,planeDegreeM_steps,planeDegreeM_out]
    split_ifs <;> simp only [Meter.localOp,Meter.both,ha,hb]

assert_kernel_only candidatesM_out
assert_kernel_only candidatesM_steps
assert_kernel_only planeDegreeM_out
assert_kernel_only planeDegreeM_steps
assert_kernel_only diffAtM_out
assert_kernel_only diffAtM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
