import TetraStereo.Combinatorics.UniversalMolJointJetsMeter

/-!
# Exact work of computing the simultaneous search bound

The vertical cut bound counts degree in one variable only. By contrast,
the exceptional probe count uses total degrees. Charge separate syntax
walks for these two quantities and generate the derivative list once
for both of its uses in the tested list.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Work HexagonCage.Runtime

private def verticalM : Plane → Meter ℕ
  | .var i => unitOp (if i = 1 then 1 else 0)
  | .rat _ => unitOp 0
  | .add a b | .sub a b => (verticalM a).both (verticalM b) max
  | .mul a b => (verticalM a).both (verticalM b) (· + ·)

private theorem verticalM_out (e : Plane) :
    (verticalM e).out = Energy.scalarDegree 1 e := by
  induction e <;> simp_all only [verticalM,Energy.scalarDegree,unitOp,Meter.both]

private theorem verticalM_steps (e : Plane) :
    (verticalM e).steps = exprNodes e := by
  induction e <;> simp_all only [verticalM,exprNodes,unitOp,Meter.both]

def verticalBoundM : Graph → Meter ℕ
  | .top | .bot => unitOp 0
  | .lt a b | .le a b | .eq a b => (verticalM a).both (verticalM b) max
  | .and f g | .or f g => (verticalBoundM f).both (verticalBoundM g) (· + ·)
  | .not f => (verticalBoundM f).localOp id

variable (f : Graph)

@[simp] theorem verticalBoundM_out :
    (verticalBoundM f).out = Energy.cutBound 1 f := by
  induction f <;> simp_all only [verticalBoundM,unitOp,Meter.both,Meter.localOp,id,
    verticalM_out,Energy.cutBound,Energy.scalarDegree]

theorem verticalBoundM_steps : (verticalBoundM f).steps = formulaNodes f := by
  induction f <;> simp_all only [verticalBoundM,unitOp,Meter.both,Meter.localOp,
    verticalM_steps,formulaNodes]

def testedM : Meter (List Plane) :=
  append (candidatesM f) ((jetsM f).next fun xs =>
    append (unitOp xs) (emit xs (diffAtM 1)))

def testedCost :=
  let rest := 1 + cells (jets f) (diffAtCost 1) + (jets f).length + 1
  candidatesCost f + (jetsCost f + rest + 1) + (candidates f).length + 1

@[simp] theorem testedM_out : (testedM f).out = tested f := by
  simp only [testedM,append,candidatesM_out,Meter.next,jetsM_out,unitOp,
    emit,diffAtM_out,tested]

theorem testedM_steps : (testedM f).steps = testedCost f := by
  simp only [testedM,append,candidatesM_out,candidatesM_steps,Meter.next,jetsM_out,
    jetsM_steps,unitOp,emit,diffAtM_steps,testedCost]

private def totalM : List Plane → Meter ℕ
  | [] => unitOp 0
  | e::es => (planeDegreeM e).both (totalM es) (· + ·)

private theorem totalM_out (es : List Plane) :
    (totalM es).out = (es.map Expr.degree).sum := by
  induction es <;> simp_all only [totalM,unitOp,Meter.both,planeDegreeM_out,
    List.map_nil,List.map_cons,List.sum_nil,List.sum_cons]

private theorem totalM_steps (es : List Plane) :
    (totalM es).steps = cells es exprNodes := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [totalM,Meter.both,planeDegreeM_steps,ih]
    simp only [cells,List.map_cons,List.sum_cons]
    omega

def costM := (testedM f).next totalM
def costSteps := testedCost f + cells (tested f) exprNodes + 1

@[simp] theorem costM_out : (costM f).out = cost f := by
  simp only [costM,Meter.next,testedM_out,totalM_out,cost]

theorem costM_steps : (costM f).steps = costSteps f := by
  simp only [costM,Meter.next,testedM_out,testedM_steps,totalM_steps,costSteps]

def boundM := (verticalBoundM f).both (costM f) (· * ·)
def boundCost := formulaNodes f + costSteps f + 1

@[simp] theorem boundM_out : (boundM f).out = bound f := by
  simp only [boundM,Meter.both,verticalBoundM_out,costM_out,bound]

theorem boundM_steps : (boundM f).steps = boundCost f := by
  simp only [boundM,Meter.both,verticalBoundM_steps,costM_steps,boundCost]

assert_kernel_only verticalBoundM_out
assert_kernel_only verticalBoundM_steps
assert_kernel_only testedM_out
assert_kernel_only testedM_steps
assert_kernel_only costM_out
assert_kernel_only costM_steps
assert_kernel_only boundM_out
assert_kernel_only boundM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
