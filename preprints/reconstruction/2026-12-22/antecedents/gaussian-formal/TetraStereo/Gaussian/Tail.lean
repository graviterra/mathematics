import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit Gaussian tail comparison

Write the two tails with their usual real densities. At every threshold a ≥ 2,
translating to the positive half-line reduces the estimates to a single
function g. Its integral is at most one half, and g(2x) ≤ g(x)².
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace Gaussian.Tail

/-- Standard normal upper tail at threshold a. -/
def upper (a : ℝ) : ℝ := ∫ x : ℝ in Ici a, exp (-(x ^ 2) / 2) / √(2 * π)

/-- Upper tail at threshold a for a centered normal of variance one half. -/
def common (a : ℝ) : ℝ := ∫ x : ℝ in Ici a, exp (-(x ^ 2)) / √π

private lemma translate (a : ℝ) (f : ℝ → ℝ) :
    (∫ x in Ici a, f x) = ∫ x in Ioi (0 : ℝ), f (a + x) := by
  rw [integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi, ← integral_add_left_eq_self _ a]
  congr 1
  ext x
  simp [indicator, mem_Ioi]

private lemma dilate (f : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), f (2 * x)) = (2 : ℝ)⁻¹ * ∫ x in Ioi (0 : ℝ), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← smul_eq_mul, ← abs_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num),
    ← Measure.integral_comp_mul_left]
  congr 1
  ext x
  simp [indicator, mem_Ioi, mul_pos_iff_of_pos_left]

private lemma half_bound (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : ∀ x, 0 < x → f x ≤ exp (-2 * x)) :
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0 : ℝ), f x) ≤ 1 / 2 := by
  have hnn (μ : Measure ℝ) : 0 ≤ᵐ[μ] f := Eventually.of_forall fun x => (hp x).le
  have hbound : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x)) ≤ ENNReal.ofReal (1 / 2) := by
    have heq : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 :=
      iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ => exists_nat_ge x
    have hmono : Monotone (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) :=
      fun _ _ hmn => Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn)
    rw [← heq, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Ioc (hnn _)]
    apply ENNReal.ofReal_le_ofReal
    have hcont : Continuous (fun x : ℝ => exp (-2 * x)) := by fun_prop
    refine (setIntegral_mono_on hf.integrableOn_Ioc hcont.integrableOn_Ioc
      measurableSet_Ioc (fun x hx => h x hx.1)).trans ?_
    rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg n),
      intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-2 : ℝ) ≠ 0),
      integral_exp, mul_zero, exp_zero, smul_eq_mul]
    linarith [exp_pos (-2 * (n : ℝ))]
  have hi : IntegrableOn f (Ioi 0) :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hnn _)).2
      (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1/2)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (hnn _)]
  exact hbound

variable {a : ℝ}
private def g (a x : ℝ) := exp (-a * x - x ^ 2 / 2)

private lemma g_bound (ha : 2 ≤ a) : (∫ x in Ioi (0 : ℝ), g a x) ≤ 1 / 2 :=
  (half_bound (g a) (by unfold g; fun_prop) (fun _ => exp_pos _)
    (fun x hx => exp_le_exp.mpr (by nlinarith [sq_nonneg x]))).2

private lemma sq_int (ha : 2 ≤ a) : IntegrableOn (fun x => g a x ^ 2) (Ioi 0) := by
  refine (half_bound (fun x => g a x ^ 2) (by unfold g; fun_prop) (fun _ => pow_pos (exp_pos _) _) ?_).1
  intro x hx
  simp only [g]
  rw [sq (exp _), ← exp_add]
  exact exp_le_exp.mpr (by nlinarith [sq_nonneg x])

private lemma twice_int (ha : 2 ≤ a) : IntegrableOn (fun x => g a (2 * x)) (Ioi 0) := by
  refine (half_bound (fun x => g a (2 * x)) (by unfold g; fun_prop) (fun _ => exp_pos _) ?_).1
  intro x hx
  exact exp_le_exp.mpr (by nlinarith [sq_nonneg x])

private lemma sq_bound (ha : 2 ≤ a) :
    (∫ x in Ioi (0 : ℝ), g a x) ^ 2 ≤ ∫ x in Ioi (0 : ℝ), g a x ^ 2 := by
  have hd := setIntegral_mono_on (twice_int ha) (sq_int ha) measurableSet_Ioi (by
    intro x _
    rw [g, g, sq (exp _), ← exp_add]
    exact exp_le_exp.mpr (by nlinarith [sq_nonneg x]))
  rw [dilate] at hd
  have hn : 0 ≤ ∫ x in Ioi (0 : ℝ), g a x := integral_nonneg fun _ => (exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left (g_bound ha) hn]

private lemma sq_pos (ha : 2 ≤ a) : 0 < ∫ x in Ioi (0 : ℝ), g a x ^ 2 := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg (g a x)) (sq_int ha)]
  have hs : Function.support (fun x => g a x ^ 2) = univ := by
    ext x
    simp [Function.mem_support, g, Real.exp_ne_zero]
  rw [hs, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

private lemma p_eq (a : ℝ) : upper a = exp (-(a^2)/2) * (∫ x in Ioi (0 : ℝ), g a x) / √(2 * π) := by
  rw [upper, integral_div, translate a, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [g]
  rw [← exp_add]
  congr 1
  ring

private lemma q_eq (a : ℝ) : common a = exp (-(a^2)/2) ^ 2 * (∫ x in Ioi (0 : ℝ), g a x ^ 2) / √π := by
  rw [common, integral_div, translate a, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [g]
  rw [sq (exp _), sq (exp _), ← exp_add, ← exp_add, ← exp_add]
  congr 1
  ring

/-- The square of the standard tail loses by a factor strictly larger than three. -/
theorem gap_at (ha : 2 ≤ a) : 3 * (upper a) ^ 2 < common a := by
  have hp := Real.sin_lt (show 0 < π / 6 by positivity)
  rw [sin_pi_div_six] at hp
  have hs : 3 < 2 * √π := by
    nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg π]
  have hu := (mul_le_mul_of_nonneg_left (sq_bound ha) (show (0 : ℝ) ≤ 3 by norm_num)).trans_lt
    (mul_lt_mul_of_pos_right hs (sq_pos ha))
  rw [p_eq, q_eq, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * π)]
  conv_lhs => rw [← Real.sq_sqrt Real.pi_pos.le]
  field_simp
  exact hu

def p := upper 2
def q := common 2
theorem gap : 3 * p ^ 2 < q := gap_at le_rfl

#print axioms gap_at
#print axioms gap

end Gaussian.Tail
