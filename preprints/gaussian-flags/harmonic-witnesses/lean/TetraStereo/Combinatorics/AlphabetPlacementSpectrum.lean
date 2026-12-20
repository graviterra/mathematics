import TetraStereo.Combinatorics.AlphabetPlacementClock

/-!
# The finite covariance formula

Give threshold k the mass log₂((k+1)/k)/N for each of the N outcomes.
The overlap matrix of a nested entropy chain is the integral of the
outer products of the separation indicators against these masses.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet Fintype Real Expression
open scoped Classical
noncomputable section
variable {A X : Type} [Fintype A] {v : ℝ → A → X} {first : ℝ}

def weight (N k : ℕ) := (log ((k+1:ℕ):ℝ) - log (k:ℝ)) / N / log 2

theorem weight_pos {k N : ℕ} (hk : k ∈ Finset.Ico 1 N) : 0 < weight N k := by
  have ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
  have i : 0 < (k:ℝ) := by exact_mod_cast lo
  have j : (k:ℝ) < ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.lt_succ_self _
  have n : 0 < (N:ℝ) := by exact_mod_cast (lo.trans hi.le : 1 ≤ N)
  exact div_pos (div_pos (sub_pos.mpr (Real.log_lt_log i j)) n) (Real.log_pos (by norm_num))

def spectrum (v : ℝ → A → X) (f : ℝ → ℝ) :=
  ∑ a, ∑ k ∈ Finset.Ico 1 (card A), weight (card A) k * f (clock v a k)

theorem spectrum_mul (v : ℝ → A → X) (f : ℝ → ℝ) (c : ℝ) :
    spectrum v (fun r => c * f r) = c * spectrum v f := by
  simp only [spectrum,Finset.mul_sum,mul_left_comm]

theorem eval_spectrum (v : ℝ → A → X) (f : Option ℝ → ℝ → ℝ) (x : Expression) :
    x.eval (fun i => spectrum v (f i)) =
      spectrum v (fun r => x.eval (fun i => f i r)) := by
  induction x with
  | initial a => exact (spectrum_mul _ (f none) _).symm
  | unit t => rfl
  | add x y p q =>
    rw [eval,p,q]
    simp only [spectrum,eval,mul_add,Finset.sum_add_distrib]
  | times a _ x p =>
    rw [eval,p]
    exact (spectrum_mul _ (fun r => x.eval (fun i => f i r)) _).symm

namespace LossPath
variable (h : LossPath v first)
include h

theorem fiberSum (a : A) (t : ℝ) :
    (∑ k ∈ Finset.Ico 1 (card A), weight (card A) k * stepAt (clock v a k) (some t)) =
      (Real.log (card A) - Real.log (mass (v t) a)) / card A / Real.log 2 := by
  let m := (cell v a t).card
  have lo : 1 ≤ m := cell_one _ _
  have hi : m ≤ card A := Finset.card_le_univ _
  have eq : (Finset.Ico 1 (card A)).filter (fun k => t ≤ clock v a k) =
      Finset.Ico m (card A) := by
    ext k
    rw [Finset.mem_filter,Finset.mem_Ico,Finset.mem_Ico]
    constructor
    · rintro ⟨hk,e⟩
      exact ⟨(h.clockTest a (Finset.mem_Ico.mpr hk) t).mpr e,hk.2⟩
    · rintro ⟨hk,kb⟩
      have e := And.intro (lo.trans hk) kb
      exact ⟨e,(h.clockTest a (Finset.mem_Ico.mpr e) t).mp hk⟩
  simp only [stepAt,mul_ite,mul_one,mul_zero,← Finset.sum_filter,eq,weight]
  rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_Ico_eq_sub _ hi]
  have telescope (l : ℕ) : ∑ k ∈ Finset.range l, (log ((k+1:ℕ):ℝ) - log (k:ℝ)) =
      log (l:ℝ) - log (0:ℝ) :=
    by simpa only [Nat.cast_zero] using Finset.sum_range_sub (fun k : ℕ => log (k:ℝ)) l
  rw [telescope,telescope,sub_sub_sub_cancel_right]
  rfl

theorem tail [Nonempty A] (t : ℝ) :
    spectrum v (fun r => stepAt r (some t)) = entropy (v t) / log 2 := by
  have a : (card A:ℝ) ≠ 0 := by exact_mod_cast (card_pos (α := A)).ne'
  simp only [spectrum,h.fiberSum,← Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,entropy,sub_div]
  field_simp

theorem overlapSpectrum [Nonempty A] {b : ℝ} (early : b ≤ first) (i j : Option ℝ) :
    overlap v b i j = spectrum v (fun r => stepAt r i * stepAt r j) := by
  rw [overlap,← h.tail]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k hk
  have u := (h.clockTest a hk b).mp (by
    rw [h.firstCell a early,Finset.card_singleton]
    exact (Finset.mem_Ico.mp hk).1)
  cases i <;> cases j <;> simp [stepAt,u]
  split_ifs <;> simp_all

theorem gramSpectrum [Nonempty A] {b : ℝ} (early : b ≤ first) (x y : Expression) :
    gram (overlap v b) x y = spectrum v (fun r => x.eval (stepAt r) * y.eval (stepAt r)) := by
  have z (i : Option ℝ) : y.eval (overlap v b i) =
      spectrum v (fun r => y.eval (stepAt r) * stepAt r i) := by
    have e : overlap v b i = fun j => spectrum v (fun r => stepAt r i * stepAt r j) :=
      funext (h.overlapSpectrum early i)
    rw [e,eval_spectrum]
    apply congrArg (spectrum v)
    funext r
    rw [evalMul,mul_comm]
  rw [gram]
  simp_rw [z]
  rw [eval_spectrum]
  apply congrArg (spectrum v)
  funext r
  rw [evalMul,mul_comm]

end LossPath
#print axioms weight_pos
#print axioms LossPath.fiberSum
#print axioms LossPath.tail
#print axioms LossPath.overlapSpectrum
#print axioms LossPath.gramSpectrum
end
end Graviterra.AlphabetPlacement
