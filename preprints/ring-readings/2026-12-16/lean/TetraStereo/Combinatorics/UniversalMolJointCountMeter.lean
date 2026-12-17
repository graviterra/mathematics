import TetraStereo.Combinatorics.UniversalMolJointCountScalar
import TetraStereo.Combinatorics.UniversalCellDecode

/-!
# Arithmetic RAM cost of exact scalar counting

Compute coefficients once. The interval test either ends the search or
passes the same coefficients to the rank tests. Count successful ranks
directly, without building the rank list. Each rank test pays for the
full construction of its root predicate and the decision procedure.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Cell Universal.Work HexagonCage.Runtime

private def degreeM : Expr Unit → Meter ℕ
  | .var _ => unitOp 1
  | .rat _ => unitOp 0
  | .add a b | .sub a b => (degreeM a).both (degreeM b) max
  | .mul a b => (degreeM a).both (degreeM b) (· + ·)

private theorem degreeM_out (e : Expr Unit) : (degreeM e).out = Energy.scalarDegree () e := by
  induction e <;> simp_all [degreeM,Energy.scalarDegree,unitOp,Meter.both]

private theorem degreeM_steps (e : Expr Unit) : (degreeM e).steps = exprNodes e := by
  induction e <;> simp_all only [degreeM,exprNodes,unitOp,Meter.both]

def cutBoundM : Formula Unit → Meter ℕ
  | .top | .bot => unitOp 0
  | .lt a b | .le a b | .eq a b => (degreeM a).both (degreeM b) max
  | .and f g | .or f g => (cutBoundM f).both (cutBoundM g) (· + ·)
  | .not f => (cutBoundM f).localOp id

variable (f : Formula Unit) (q : List ℚ)

theorem cutBoundM_out : (cutBoundM f).out = Energy.cutBound () f := by
  induction f <;> simp_all only [cutBoundM,unitOp,Meter.both,Meter.localOp,id,
    degreeM_out,Energy.cutBound,Energy.scalarDegree]

theorem cutBoundM_steps : (cutBoundM f).steps = formulaNodes f := by
  induction f <;> simp_all only [cutBoundM,unitOp,Meter.both,Meter.localOp,
    degreeM_steps,formulaNodes]

private def wideWithM : Meter Bool :=
  ((codeExprM q).localOp fun e => f.and (Formula.eq e 0).not).next (decideSatM [()])

private def wideWithCost :=
  q.length + 1 + 1 + work [()] (f.and (Formula.eq (codeExpr q) 0).not) + 1

private theorem wideWithM_out :
    (wideWithM f (cutCoeffs f)).out = Choice.wide f := by
  simp only [wideWithM,Meter.next,Meter.localOp,codeExprM_out,decideSatM_out,
    Choice.wide,Choice.offCuts]

private theorem wideWithM_steps : (wideWithM f q).steps = wideWithCost f q := by
  simp only [wideWithM,Meter.next,Meter.localOp,codeExprM_steps,codeExprM_out,
    decideSatM_steps,wideWithCost]

def wideM := (cutCoeffsM f).next (wideWithM f)
def wideCost := cutCoeffsCost f + wideWithCost f (cutCoeffs f) + 1

@[simp] theorem wideM_out : (wideM f).out = Choice.wide f := by
  simp only [wideM,Meter.next,cutCoeffsM_out,wideWithM_out]

theorem wideM_steps : (wideM f).steps = wideCost f := by
  simp only [wideM,Meter.next,cutCoeffsM_steps,cutCoeffsM_out,wideWithM_steps,wideCost]

def rankAcceptM (j : ℕ) :=
  ((decodeRootM (q,j)).localOp f.and).next (decideSatM [()])

def rankAcceptCost (j : ℕ) :=
  decodeCost (q,j) + 1 + work [()] (f.and (decodeRoot (q,j))) + 1

theorem rankAcceptM_out (j : ℕ) : (rankAcceptM f q j).out = rankAccept f q j := by
  simp only [rankAcceptM,Meter.next,Meter.localOp,decodeRootM_out,decideSatM_out,rankAccept]

theorem rankAcceptM_steps (j : ℕ) : (rankAcceptM f q j).steps = rankAcceptCost f q j := by
  simp only [rankAcceptM,Meter.next,Meter.localOp,(decodeRootM_spec (q,j)).2,
    decodeRootM_out,decideSatM_steps,rankAcceptCost]

private def tallyM : ℕ → Meter ℕ
  | 0 => unitOp 0
  | j+1 => (tallyM j).both (rankAcceptM f q j) fun n yes => if yes then n+1 else n

private def tallyCost : ℕ → ℕ
  | 0 => 1
  | j+1 => tallyCost j + rankAcceptCost f q j + 1

private theorem tallyM_out (n : ℕ) :
    (tallyM f q n).out = ((List.range n).filter (rankAccept f q)).length := by
  induction n with
  | zero => rfl
  | succ j ih =>
    cases h : rankAccept f q j <;>
      simp [tallyM,Meter.both,rankAcceptM_out,ih,List.range_succ,List.filter_append,h]

private theorem tallyM_steps (n : ℕ) : (tallyM f q n).steps = tallyCost f q n := by
  induction n <;> simp_all only [tallyM,tallyCost,unitOp,Meter.both,rankAcceptM_steps]

def scalarCountM : Meter (Option ℕ) :=
  (cutCoeffsM f).next fun coeff => (wideWithM f coeff).next fun yes =>
    if yes then unitOp none
    else ((cutBoundM f).next (tallyM f coeff)).localOp some

def scalarCountCost :=
  let coeff := cutCoeffs f
  let tail := if Choice.wide f then 1
    else formulaNodes f + tallyCost f coeff (Energy.cutBound () f) + 1 + 1
  cutCoeffsCost f + (wideWithCost f coeff + tail + 1) + 1

@[simp] theorem scalarCountM_out : (scalarCountM f).out = scalarCount f := by
  cases h : Choice.wide f <;>
    simp [scalarCountM,Meter.next,Meter.localOp,unitOp,wideWithM_out,h,
      cutBoundM_out,tallyM_out,scalarRanks,scalarCount]

theorem scalarCountM_steps : (scalarCountM f).steps = scalarCountCost f := by
  cases h : Choice.wide f <;>
    simp only [scalarCountM,Meter.next,Meter.localOp,unitOp,wideWithM_out,
      wideWithM_steps,cutCoeffsM_steps,cutCoeffsM_out,cutBoundM_steps,cutBoundM_out,
      tallyM_steps,scalarCountCost,h,Bool.false_eq_true,if_false,if_true]

assert_kernel_only cutBoundM_out
assert_kernel_only cutBoundM_steps
assert_kernel_only wideM_out
assert_kernel_only wideM_steps
assert_kernel_only rankAcceptM_out
assert_kernel_only rankAcceptM_steps
assert_kernel_only scalarCountM_out
assert_kernel_only scalarCountM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
