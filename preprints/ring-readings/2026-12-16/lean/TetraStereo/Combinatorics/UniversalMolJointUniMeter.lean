import TetraStereo.Combinatorics.UniversalMolJointUni
import TetraStereo.Combinatorics.UniversalMeterCarbon
import TetraStereo.Combinatorics.UniversalMeterDecide

/-!
# Arithmetic cost of checking a one-parameter word

The generation count assumes indexed readings stored as references to
expression trees. One fixed template constructs each local row or pair
test. The elimination and final evaluation terms use the actual syntax,
including repeated subexpressions. These terms need not be small.
The count excludes finding the word and the bit cost of rationals.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
open Universal Universal.Work HexagonCage.Runtime

variable {n : ℕ} (cs : List (Constraint (Fin n))) (w : Word (Fin n) (Expr Unit))
    (r s : Expr Unit)

def uniFormulaM : Meter (Formula Unit) :=
  (⟨List.finRange n,loop n 1⟩ : Meter _).next fun xs =>
    let sep := allListM xs fun i => allListM xs fun j =>
      unitOp (if i = j then Formula.top else Formula.lt 0 (w.uniSq r s i j))
    let tests := allListM cs fun c => unitOp (uniRow w r s c)
    sep.both tests fun x y =>
      .and (.lt 0 w.d) (.and (.lt 0 w.h)
        (.and (.eq (w.d*r) 1) (.and (.eq (w.h*s) 1) (.and x y))))

theorem uniFormulaM_out :
    (uniFormulaM cs w r s).out = uniFormula cs w r s := rfl

theorem uniFormulaM_steps :
    (uniFormulaM cs w r s).steps = 2*n^2 + 4*n + 2*cs.length + 5 := by
  simp only [uniFormulaM,Meter.next,Meter.both,allListM,unitOp,cells_const,
    List.length_finRange,loop]
  ring

def uniM : Meter Bool := (uniFormulaM cs w r s).next (decideSatM [()])

theorem uniM_out : (uniM cs w r s).out = uni cs w r s := by
  simp only [uniM,Meter.next,uniFormulaM_out,decideSatM_out,uni]

theorem uniM_steps :
    let f := uniFormula cs w r s
    (uniM cs w r s).steps =
      2*n^2 + 4*n + 2*cs.length + 9 + stageCost () f + formulaNodes (eliminate () f) := by
  simp only [uniM,Meter.next,uniFormulaM_out,uniFormulaM_steps,decideSatM_steps,
    work,stages,project]
  ring

assert_kernel_only uniFormulaM_out
assert_kernel_only uniFormulaM_steps
assert_kernel_only uniM_out
assert_kernel_only uniM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
