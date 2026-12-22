import TetraStereo.Gaussian.ScalarNegativeReverseEigen
import TetraStereo.Gaussian.ScalarNegativeSharp
import Mathlib.Tactic.FieldSimp

/-!
# Graviterra — both directional profiles at every price

The five-copy example has the same first atom on both sides, with
mass three fifths. The other two fifths have degree four for columns
and degree two for rows. In particular the general coincidence up
to price two has the largest possible universal range.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Set Function Hat Shear ScalarTerms ScalarTable ScalarIteration

def shape (m q : ℝ) := (3/5) * max (q-1) 0 + (2/5) * max (q-m) 0

theorem initial_shape {m q : ℝ} (a : 1 ≤ q) (b : q ≤ m) :
    shape m q = (q - 1) * (3/5) := by
  rw [shape,max_eq_left (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr b)]
  ring

theorem final_shape {m q : ℝ} (a : 1 ≤ m) (b : m ≤ q) :
    shape m q = q - (3+2*m)/5 := by
  rw [shape,max_eq_left (sub_nonneg.mpr (a.trans b)),max_eq_left (sub_nonneg.mpr b)]
  ring

theorem shape_of_lines {m : ℝ} {f : ℝ → ℝ} (d : 1 < m) (p : RealDegree.Profile f)
    (lo : ∀ q : ℝ, 1 ≤ q → (q-1)*(3/5) ≤ f q)
    (hi : ∀ q : ℝ, 1 ≤ q → q - (3+2*m)/5 ≤ f q)
    (e : f m ≤ (m-1)*(3/5)) : f = shape m := by
  funext q
  rcases le_total q 1 with l|l
  · rw [p.vanish q l,shape,max_eq_right (sub_nonpos.mpr l),
      max_eq_right (sub_nonpos.mpr (l.trans d.le))]
    ring
  rcases le_total q m with h|h
  · rw [initial_shape l h]
    refine le_antisymm ?_ (lo q l)
    have pos : 0 < m-1 := sub_pos.mpr d
    have a := div_nonneg (sub_nonneg.mpr h) pos.le
    have b := div_nonneg (sub_nonneg.mpr l) pos.le
    have w : (m-q)/(m-1) + (q-1)/(m-1) = 1 := by
      rw [← add_div,sub_add_sub_cancel,div_self pos.ne']
    have g := p.convex.2 (mem_univ (1:ℝ)) (mem_univ m) a b w
    have r : (m-q)/(m-1) * 1 + (q-1)/(m-1) * m = q := by
      field_simp
      ring
    simp only [smul_eq_mul,r,p.vanish 1 le_rfl,mul_zero,zero_add] at g
    refine g.trans ((mul_le_mul_of_nonneg_left e b).trans_eq ?_)
    rw [← mul_assoc,div_mul_cancel₀ _ pos.ne']
  rw [final_shape d.le h]
  exact le_antisymm (by linarith only [e,p.bound m q h]) (hi q l)

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V Five u hu)]
local notation "X" => candidate u hu
local notation "S" => model Five u hu
local notation "P" => experimentSet u hu

theorem column_profile : History.curve (tests u hu).completed X = shape 4 := by
  refine shape_of_lines (by norm_num) (History.profile (tests u hu).inside (tests u hu).closed
    (candidate_keeps u hu)) (lower u hu) ?_ ?_
  · intro q hq
    linarith only [upper_line u hu q hq]
  linarith only [ceiling u hu]

theorem row_profile : Negative.rowCurve (tests u hu).completed X = shape 2 := by
  have p := Negative.profile (tests u hu).inside (tests u hu).closed (tests u hu).linear
    (candidate_graph u hu) (candidate_keeps u hu)
  have e (q : ℝ) (h : q ≤ 2) :
      Negative.rowCurve (tests u hu).completed X q = History.curve (tests u hu).completed X q :=
    Negative.short (candidate_graph u hu) (tests u hu).inside (tests u hu).closed
      (tests u hu).linear (candidate_keeps u hu) h
  refine shape_of_lines (by norm_num) p ?_ ?_ ?_
  · intro q hq
    rcases le_total q 2 with h|h
    · rw [e _ h]
      exact lower u hu _ hq
    linarith only [reversed_line u hu q hq,h]
  · intro q hq
    linarith only [reversed_line u hu q hq]
  rw [e _ le_rfl,column_profile,initial_shape (by norm_num) (by norm_num)]

theorem gap_at (q : ℝ) :
    Negative.rowCurve (tests u hu).completed X q - History.curve (tests u hu).completed X q =
      (2/5) * (max (q-2) 0 - max (q-4) 0) := by
  rw [row_profile,column_profile,shape,shape]
  ring

theorem separates (q : ℝ) :
    History.curve (tests u hu).completed X q < Negative.rowCurve (tests u hu).completed X q ↔
    2 < q := by
  rw [← sub_pos,gap_at,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 2/5),sub_pos]
  rcases le_total q 2 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (by linarith only [h]))]
    exact iff_of_false (lt_irrefl _) h.not_gt
  rw [max_eq_left (sub_nonneg.mpr h),max_lt_iff,sub_pos]
  exact and_iff_right (by linarith)

theorem violation_range (q : ℝ) :
    (rank (select source '' P) + Fintype.card Unit * History.curve (tests u hu).completed X q <
      q * (score (ranked S) P source target out (shear Five u hu) -
        score (ranked S) P source target out X)) ↔ 7/2 < q := by
  rw [input_eq,Fintype.card_unit,Nat.cast_one,one_mul,reference_score,loss,
    sub_zero,mul_one,column_profile]
  rcases le_total q 1 with a|a
  · rw [shape,max_eq_right (sub_nonpos.mpr a),
      max_eq_right (sub_nonpos.mpr (by linarith only [a]))]
    constructor <;> intro e <;> linarith only [e,a]
  rcases le_total q 4 with b|b
  · rw [initial_shape a b]
    constructor <;> intro e <;> linarith only [e]
  rw [final_shape (by norm_num) b]
  exact iff_of_true (by linarith) (by linarith)

#print axioms shape_of_lines
#print axioms column_profile
#print axioms row_profile
#print axioms gap_at
#print axioms separates
#print axioms violation_range

end Graviterra.Gaussian.Cycle.Fork
end
