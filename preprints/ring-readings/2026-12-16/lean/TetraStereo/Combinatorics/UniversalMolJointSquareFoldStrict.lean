import TetraStereo.Combinatorics.UniversalMolJointSquareFoldDimension

/-!
# Two readings on strict cycles even when rotations can change labels

The complete labelled chart transforms under the quarter turn by a
simultaneous sign change. Squaring in the complex plane removes precisely
that ambiguity. The resulting chart has no continuously extending
replacement with the same number of readings.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename Set

variable {p q : Map4}

theorem chart_neg (hp : Realizes rows p) (hq : Realizes rows q) :
    code p = -code q ↔ A p = B q ∧ B p = A q ∧ vol p = -vol q := by
  constructor
  · intro eq
    have x : A p - B p = B q - A q := by
      have e : A p - B p = -(A q - B q) := congrArg Prod.fst eq
      linarith only [e]
    have y : (code p).2 = -(code q).2 := congrArg Prod.snd eq
    have e := code_equation hp
    rw [y,neg_sq] at e
    have z := code_equation hq
    have f : (A p - B q) * (4*(code q).2^2*(B p+B q) + 2) = 0 := by
      linear_combination e - z + (1 + 4*(code q).2^2*B q)*x
    have u : Feasible (A p) (B p) := necessary hp
    have v : Feasible (A q) (B q) := necessary hq
    have pos : 0 < 4*(code q).2^2*(B p+B q) + 2 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (add_pos u.2.1 v.2.1).le) (by norm_num)
    have a := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right pos.ne')
    have b : B p = A q := by linarith only [a,x]
    refine ⟨a,b,?_⟩
    change vol p / (A p * B p) = -(vol q / (A q * B q)) at y
    rw [a,b,mul_comm (B q),← neg_div] at y
    exact (div_left_inj' (mul_pos v.1 v.2.1).ne').mp y
  rintro ⟨a,b,v⟩
  rw [code,code,a,b,v,neg_div,mul_comm (B q)]
  exact Prod.ext (show B q - A q = -(A q - B q) by ring) rfl

noncomputable def doubled (p : Map4) :=
  Complex.equivRealProdCLM ((Complex.equivRealProdCLM.symm (code p))^2)

theorem doubled_exact : ContinuousOn doubled (Realizes rows) ∧ Identifies rotations doubled := by
  constructor
  · exact Complex.equivRealProdCLM.continuous.comp_continuousOn
      ((Complex.equivRealProdCLM.symm.continuous.comp_continuousOn code_continuous).pow 2)
  intro p q hp hq
  rw [doubled,doubled,Complex.equivRealProdCLM.injective.eq_iff,
    sq_eq_sq_iff_eq_or_eq_neg,← map_neg,Complex.equivRealProdCLM.symm.injective.eq_iff,
    Complex.equivRealProdCLM.symm.injective.eq_iff,code_iff hp hq,chart_neg hp hq,
    rotations_iff (edges hp) (edges hq),Linked,triple_exact.2 p q hp hq]

assert_kernel_only chart_neg
assert_kernel_only doubled_exact

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
