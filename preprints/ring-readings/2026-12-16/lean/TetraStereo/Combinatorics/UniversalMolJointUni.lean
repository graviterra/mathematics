import TetraStereo.Combinatorics.UniversalMolJointWord
import TetraStereo.Combinatorics.UniversalMolDistanceEmbed
import TetraStereo.Combinatorics.UniversalMolDistanceLocal
import TetraStereo.Combinatorics.UniversalDecide

/-!
# Exact verification of an axial word in one real parameter

The input consists of rational polynomials for the axial readings and
two more polynomials giving reciprocal scales at the same parameter.
The verifier checks both reciprocal equations. Every non-hand row uses
the induced squared distances. For a hand row, the unscaled determinant
has the correct sign because both scales must be positive. The single
existential quantifier covers all labels, constraints and scale tests.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
open HexagonStrip Universal UniversalCarbon
open scoped InnerProductSpace

variable {I : Type}

noncomputable def Word.eval (w : Word I (Expr Unit)) (t : ℝ) : Word I ℝ :=
  let ρ : Unit → ℝ := fun _ => t
  ⟨w.d.eval ρ,w.h.eval ρ,fun i => (w.a i).eval ρ,
    fun i => (w.y i).eval ρ,fun i => (w.z i).eval ρ⟩

def Word.uniSq (w : Word I (Expr Unit)) (r s : Expr Unit) (i j : I) : Expr Unit :=
  let a := w.a i - w.a j
  let y := w.y i - w.y j
  let z := w.z i - w.z j
  (a*a + (y*y + w.d*z*z)*s)*r

def Word.uniVec (w : Word I (Expr Unit)) (o i : I) : Vec Unit :=
  ![w.a i-w.a o,w.y i-w.y o,w.z i-w.z o]

def uniRow (w : Word I (Expr Unit)) (r s : Expr Unit) : Constraint I → Formula Unit
  | .hand o i j l sense =>
    sense.test (detExpr (w.uniVec o i) (w.uniVec o j) (w.uniVec o l))
  | c => localTest (w.uniSq r s) c

section
variable {w : Word I (Expr Unit)} {r s : Expr Unit} {t : ℝ}
    (hd : 0 < (w.eval t).d) (hh : 0 < (w.eval t).h)
    (hr : (w.eval t).d * r.eval (fun _ => t) = 1)
    (hs : (w.eval t).h * s.eval (fun _ => t) = 1)

private theorem raw_vec (w : Word I (Expr Unit)) (t : ℝ) (o i : I) :
    Vec.realize (fun _ => t) (w.uniVec o i) =
      !₂[(w.eval t).a i-(w.eval t).a o,(w.eval t).y i-(w.eval t).y o,
        (w.eval t).z i-(w.eval t).z o] := by
  ext k
  fin_cases k <;> rfl

include hd hh hr hs

theorem uniTable : TableOf (w.uniSq r s) (fun _ => t) (w.eval t).coords := by
  have ir : r.eval (fun _ => t) = (w.eval t).d⁻¹ := by
    apply mul_left_cancel₀ hd.ne'
    rw [hr,mul_inv_cancel₀ hd.ne']
  have is : s.eval (fun _ => t) = (w.eval t).h⁻¹ := by
    apply mul_left_cancel₀ hh.ne'
    rw [hs,mul_inv_cancel₀ hh.ne']
  intro i j
  rw [Word.coords,Word.coords,point_sub,← real_inner_self_eq_norm_sq,point_dot hd hh]
  simp only [Word.uniSq,Expr.eval_mul,Expr.eval_add,Expr.eval_sub,ir,is,div_eq_mul_inv]
  rfl

theorem uniRow_iff (c : Constraint I) :
    (uniRow w r s c).Holds (fun _ => t) ↔ c.Holds (w.eval t).coords := by
  have metric := local_iff _ _ _ (uniTable hd hh hr hs) c
  cases c with
  | hand o i j l sense =>
    have pos := mul_pos hd hh
    simp only [uniRow,Sense.test_iff,eval_detExpr,raw_vec,Constraint.Holds,
      Word.coords,point_sub,point_det hd hh]
    cases sense <;> simp only [Sense.accepts,lt_div_iff₀ pos,div_lt_iff₀ pos,zero_mul]
  | _ => exact metric
end

variable {n : ℕ} (cs : List (Constraint (Fin n))) (w : Word (Fin n) (Expr Unit))
    (r s : Expr Unit)

def uniFormula : Formula Unit :=
  .and (.lt 0 w.d) (.and (.lt 0 w.h)
    (.and (.eq (w.d*r) 1) (.and (.eq (w.h*s) 1)
      (.and (distinctTest (w.uniSq r s) (List.finRange n)) (.all cs (uniRow w r s))))))

theorem uniFormula_iff (t : ℝ) :
    (uniFormula cs w r s).Holds (fun _ => t) ↔
      0 < (w.eval t).d ∧ 0 < (w.eval t).h ∧
      (w.eval t).d * r.eval (fun _ => t) = 1 ∧
      (w.eval t).h * s.eval (fun _ => t) = 1 ∧ Realizes cs (w.eval t).coords := by
  simp only [uniFormula,Formula.Holds,Expr.eval_mul,Expr.eval_ofNat,Nat.cast_zero,Nat.cast_one]
  apply and_congr_right
  intro hd
  apply and_congr_right
  intro hh
  apply and_congr_right
  intro hr
  apply and_congr_right
  intro hs
  have table := uniTable (w := w) (t := t) (r := r) (s := s) hd hh hr hs
  rw [Realizes,distinctTest_iff table _ List.mem_finRange,Formula.holds_all]
  simp_rw [uniRow_iff (w := w) (t := t) (r := r) (s := s) hd hh hr hs]

def uni : Bool := decideSat [()] (uniFormula cs w r s)

theorem uni_iff :
    uni cs w r s = true ↔ ∃ t : ℝ,
      0 < (w.eval t).d ∧ 0 < (w.eval t).h ∧
      (w.eval t).d * r.eval (fun _ => t) = 1 ∧
      (w.eval t).h * s.eval (fun _ => t) = 1 ∧ Realizes cs (w.eval t).coords := by
  rw [uni,decideSat_iff _ _ (by simp)]
  constructor
  · rintro ⟨ρ,h⟩
    refine ⟨ρ (),(uniFormula_iff cs w r s _).mp ?_⟩
    rwa [show (fun _ : Unit => ρ ()) = ρ by funext u; cases u; rfl]
  rintro ⟨t,h⟩
  exact ⟨fun _ => t,(uniFormula_iff cs w r s t).mpr h⟩

assert_kernel_only uniTable
assert_kernel_only uniRow_iff
assert_kernel_only uniFormula_iff
assert_kernel_only uni_iff

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
