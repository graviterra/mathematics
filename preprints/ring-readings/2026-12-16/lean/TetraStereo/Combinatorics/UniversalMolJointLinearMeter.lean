import TetraStereo.Combinatorics.UniversalMolJointLinear
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Arithmetic RAM costs of the two cheap root-code tests

The linear pattern inspects at most three list cells. A matching shape
pays for a slope test, and a nonzero slope additionally pays for negation
and division. Equality is eager through the shorter list and always
includes a rank comparison. No coefficient or code hashing is assumed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal.Cell HexagonCage.Runtime

def linearM (c : RootCode) : Meter (Option ℚ) :=
  match c.1 with
  | [a,b] => (unitOp (decide (b = 0))).next fun skip =>
    if skip then unitOp none else ((unitOp (-a)).localOp (· / b)).localOp some
  | _ => unitOp none

def linearCost (c : RootCode) : ℕ :=
  match c.1 with
  | [_,b] => if b = 0 then 3 else 5
  | _ => 1

@[simp] theorem linearM_out (c : RootCode) : (linearM c).out = linear c := by
  unfold linearM linear
  generalize c.1 = xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨x,xs⟩⟩⟩
  · rfl
  · rfl
  · simp only [Meter.next,unitOp,decide_eq_true_eq]
    split <;> rfl
  rfl

theorem linearM_steps (c : RootCode) : (linearM c).steps = linearCost c := by
  unfold linearM linearCost
  split
  · simp only [Meter.next,unitOp,decide_eq_true_eq]
    split <;> rfl
  rfl

private def coeffEqM : List ℚ → List ℚ → Meter Bool
  | [], [] => unitOp true
  | a::as, b::bs => (unitOp (decide (a=b))).and (coeffEqM as bs)
  | _, _ => unitOp false

private theorem coeffEqM_out (a b : List ℚ) : (coeffEqM a b).out = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [coeffEqM,unitOp]
  | cons x xs ih =>
    cases b <;> simp [coeffEqM,unitOp,Meter.and,Meter.both,ih]

private theorem coeffEqM_steps (a b : List ℚ) :
    (coeffEqM a b).steps = 2 * min a.length b.length + 1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [coeffEqM,unitOp]
  | cons x xs ih =>
    cases b with
    | nil => simp [coeffEqM,unitOp]
    | cons y ys =>
      simp only [coeffEqM,unitOp,Meter.and,Meter.both,ih,List.length_cons]
      omega

def sameM (c d : RootCode) : Meter Bool :=
  (unitOp (decide (c.2 = d.2))).and (coeffEqM c.1 d.1)

def sameCost (c d : RootCode) : ℕ := 2 * min c.1.length d.1.length + 3

@[simp] theorem sameM_out (c d : RootCode) : (sameM c d).out = same c d := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameM,Meter.and,Meter.both,unitOp,Bool.and_eq_true,decide_eq_true_eq,
    coeffEqM_out,same_iff,Prod.ext_iff,and_comm]

theorem sameM_steps (c d : RootCode) : (sameM c d).steps = sameCost c d := by
  simp only [sameM,Meter.and,Meter.both,unitOp,coeffEqM_steps,sameCost]
  omega

#guard (linearM ([7,-2],0)).steps == 5
#guard (linearM ([1,0],0)).steps == 3
#guard (linearM ([1,2,0],0)).steps == 1
#guard (sameM ([1,2],0) ([1,2,3],0)).steps == 7
#guard !(sameM ([1,2],0) ([1,2,3],0)).out
#guard (sameM zeroCode zeroCode).out

assert_kernel_only linearM_out
assert_kernel_only linearM_steps
assert_kernel_only sameM_out
assert_kernel_only sameM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
