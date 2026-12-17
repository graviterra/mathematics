import TetraStereo.Combinatorics.UniversalMolJointInverse
import TetraStereo.Combinatorics.UniversalCellAlgebraicMeterPoly
import TetraStereo.Combinatorics.UniversalPotentialMeterRename

/-!
# Arithmetic cost of the common polynomial reciprocal

The coefficient scans use one fixed template per coefficient and one
terminal step. Horner expansions share references to their arguments.
The projection and cut extraction are charged on their actual inputs.
The bound concerns this construction and excludes rational bit costs.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell Universal.Work HexagonCage.Runtime

def hornerM {I : Type} (u : Expr I) : List ℚ → Meter (Expr I)
  | [] => unitOp 0
  | a::as => (hornerM u as).localOp (fun b => .rat a + u * b)

theorem hornerM_out {I : Type} (u : Expr I) (q : List ℚ) :
    (hornerM u q).out = horner u q := by
  induction q <;> simp_all only [hornerM,horner,Meter.localOp,unitOp]

theorem hornerM_steps {I : Type} (u : Expr I) (q : List ℚ) :
    (hornerM u q).steps = q.length + 1 := by
  induction q <;> simp_all only [hornerM,Meter.localOp,unitOp,List.length_nil,List.length_cons]

def tailRecipM (u : Expr Unit) : List ℚ → Meter (Expr Unit)
  | [] => unitOp 0
  | a::as => if a = 0 then (tailRecipM u as).localOp id
      else (hornerM u as).localOp (fun b => .rat (-(a⁻¹)) * b)

theorem tailRecipM_out (u : Expr Unit) (q : List ℚ) :
    (tailRecipM u q).out = tailRecip u q := by
  induction q with
  | nil => rfl
  | cons a as ih =>
    rw [tailRecipM,tailRecip]
    split <;> simp only [Meter.localOp,id,ih,hornerM_out]

theorem tailRecipM_steps (u : Expr Unit) (q : List ℚ) :
    (tailRecipM u q).steps = q.length + 1 := by
  induction q with
  | nil => rfl
  | cons a as ih =>
    rw [tailRecipM]
    split <;> simp only [Meter.localOp,ih,hornerM_steps,List.length_cons]

def denImageM (q : List ℚ) (u : Expr Unit) : Meter (Formula Unit) :=
  let graph := (hornerM (.var true) q).both (renameEM (fun _ => true) u)
    (fun p v => Formula.and (.eq p 0) (.eq (.var false) v))
  (graph.next (eliminateM true)).next (renameFM (fun _ => ()))

theorem denImageM_out (q : List ℚ) (u : Expr Unit) :
    (denImageM q u).out = denImage q u := by
  simp only [denImageM,Meter.next,Meter.both,hornerM_out,renameEM_out,
    eliminateM_out,renameFM_out,denImage,denGraph]

theorem denImageM_steps (q : List ℚ) (u : Expr Unit) :
    (denImageM q u).steps = q.length + exprNodes u + stageCost true (denGraph q u) +
      formulaNodes (eliminate true (denGraph q u)) + 4 := by
  simp only [denImageM,Meter.next,Meter.both,hornerM_steps,renameEM_steps,
    hornerM_out,renameEM_out,eliminateM_out,eliminateM_steps,renameFM_steps,denGraph]
  omega

def inverseM (c : RootCode) (u : Expr Unit) : Meter (Expr Unit) :=
  (((denImageM c.1 u).next cutCoeffsM).next (tailRecipM u)).localOp fun v => u*v*v

def inverseCost (c : RootCode) (u : Expr Unit) : ℕ :=
  let g := denGraph c.1 u
  let f := denImage c.1 u
  c.1.length + exprNodes u + stageCost true g + formulaNodes (eliminate true g) +
    cutCoeffsCost f + (cutCoeffs f).length + 8

theorem inverseM_out (c : RootCode) (u : Expr Unit) :
    (inverseM c u).out = inverse c u := by
  simp only [inverseM,Meter.localOp,Meter.next,denImageM_out,cutCoeffsM_out,
    tailRecipM_out,inverse]

theorem inverseM_steps (c : RootCode) (u : Expr Unit) :
    (inverseM c u).steps = inverseCost c u := by
  simp only [inverseM,inverseCost,Meter.localOp,Meter.next,denImageM_out,
    denImageM_steps,cutCoeffsM_out,cutCoeffsM_steps,tailRecipM_steps]
  omega

assert_kernel_only hornerM_out
assert_kernel_only hornerM_steps
assert_kernel_only tailRecipM_out
assert_kernel_only tailRecipM_steps
assert_kernel_only denImageM_out
assert_kernel_only denImageM_steps
assert_kernel_only inverseM_out
assert_kernel_only inverseM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
