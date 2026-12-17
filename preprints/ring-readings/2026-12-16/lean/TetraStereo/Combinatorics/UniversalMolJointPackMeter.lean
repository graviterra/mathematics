import TetraStereo.Combinatorics.UniversalMolJointPack
import TetraStereo.Combinatorics.UniversalMolJointCombineMeter

/-!
# Arithmetic work of finite packet compression

Charge the traversal of every substituted polynomial. Newly inserted
subtrees are shared by reference. Each access to a named decoder scans
the full tag list under the eager cost convention.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell HexagonCage.Runtime

open Universal.Work
variable {α : Type}

def liftPairM (s : Scalar) (a : α × Scalar) : Meter (α × Scalar) :=
  (substEM (fun _ => unitOp s) a.2).localOp (fun v => (a.1,v))

theorem liftPairM_out (s : Scalar) (a : α × Scalar) :
    (liftPairM s a).out = liftPair s a := by
  simp only [liftPairM,Meter.localOp,substEM_out,unitOp,liftPair]

theorem liftPairM_steps (s : Scalar) (a : α × Scalar) :
    (liftPairM s a).steps = exprNodes a.2 + 1 := by
  have fee (_ : Unit) : (unitOp s).steps = 0+1 := rfl
  simp only [liftPairM,Meter.localOp,substEM_steps (a := fun _ => unitOp s) fee,
    Nat.mul_zero,Nat.add_zero]

def attachM (i : α) (z : Bundle α) (m : Fork) : Meter (Bundle α) :=
  (emit z.terms (liftPairM m.left)).localOp fun ts => ⟨m.code,(i,m.right)::ts⟩

def packM : Choice.Record α → Meter (Bundle α)
  | [] => unitOp ⟨zeroCode,[]⟩
  | (i,c)::r => (packM r).next fun z => (combineM z.code c).next (attachM i z)

def packCost : Choice.Record α → ℕ
  | [] => 1
  | (_,c)::r =>
    let z := pack r
    packCost r + (combineCost z.code c + (cells z.terms (fun a => exprNodes a.2 + 1) + 1) + 1) + 1

@[simp] theorem packM_out (r : Choice.Record α) : (packM r).out = pack r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨i,c⟩ := a
    simp only [packM,pack,attachM,attach,Meter.next,Meter.localOp,emit,ih,combineM_out,
      liftPairM_out]

theorem packM_steps (r : Choice.Record α) : (packM r).steps = packCost r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨i,c⟩ := a
    simp only [packM,packCost,attachM,Meter.next,Meter.localOp,emit,ih,packM_out,
      combineM_steps,liftPairM_steps]

variable [DecidableEq α]

def lookupM (ts : List (α × Scalar)) (i : α) : Meter Scalar :=
  (first ts (fun a => unitOp (decide (i = a.1)))).localOp fun a =>
    (a.map Prod.snd).getD 0

@[simp] theorem lookupM_out (ts : List (α × Scalar)) (i : α) :
    (lookupM ts i).out = lookup ts i := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨j,v⟩ := a
    simp only [lookupM,Meter.localOp,first,unitOp,List.find?_cons,lookup] at ih ⊢
    split <;> simp_all

theorem lookupM_steps (ts : List (α × Scalar)) (i : α) :
    (lookupM ts i).steps = loop ts.length 1 + 1 := by
  simp only [lookupM,Meter.localOp,first,unitOp,cells_const]

assert_kernel_only liftPairM_out
assert_kernel_only liftPairM_steps
assert_kernel_only packM_out
assert_kernel_only packM_steps
assert_kernel_only lookupM_out
assert_kernel_only lookupM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
