import TetraStereo.Gaussian.Tail

/-!
# Explicit bounds for moving thresholds

Estimate the standard density from below on a unit interval. For the
variance-one-half density, compare its exponent to a line of slope −1.
Both comparisons use the actual half-line integrals in `Tail`.
-/

noncomputable section
open Set MeasureTheory Real Filter

namespace Gaussian.Normal

def c : ℝ := 1 / √(2 * π)

theorem c_pos : 0 < c := by unfold c; positivity

/-- Integrate the exponential majorant on finite intervals, then exhaust the ray.
This also proves integrability, independently of any tail normalization. -/
private lemma majorant (a b : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hp : ∀ x, 0 ≤ f x) (h : ∀ x, a < x → f x ≤ exp (b - x)) :
    IntegrableOn f (Ici a) ∧ (∫ x in Ici a, f x) ≤ exp (b - a) := by
  have hnn (μ : Measure ℝ) : 0 ≤ᵐ[μ] f := Eventually.of_forall hp
  have hbound : (∫⁻ x in Ioi a, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal (exp (b - a)) := by
    have heq : (⋃ n : ℕ, Ioc a (a + n)) = Ioi a := by
      apply iUnion_Ioc_eq_Ioi_self_iff.2
      intro x _
      obtain ⟨n, hn⟩ := exists_nat_ge (x - a)
      exact ⟨n, by linarith⟩
    have hmono : Monotone (fun n : ℕ => Ioc a (a + n)) :=
      fun _ _ hmn => Ioc_subset_Ioc_right (add_le_add_right (Nat.cast_le.mpr hmn) _)
    rw [← heq, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Ioc (hnn _)]
    apply ENNReal.ofReal_le_ofReal
    have he : Continuous (fun x : ℝ => exp (b - x)) := by fun_prop
    refine (setIntegral_mono_on hf.integrableOn_Ioc he.integrableOn_Ioc
      measurableSet_Ioc (fun x hx => h x hx.1)).trans ?_
    rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right (Nat.cast_nonneg n)),
      intervalIntegral.integral_comp_sub_left Real.exp, integral_exp]
    exact sub_le_self _ (exp_pos _).le
  have hi : IntegrableOn f (Ioi a) :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hnn _)).2
      (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hi, ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  apply (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (hnn _)]
  exact hbound

theorem upper_integrable (a : ℝ) :
    IntegrableOn (fun x : ℝ => exp (-(x ^ 2) / 2) / √(2 * π)) (Ici a) := by
  refine (majorant a 1 (fun x => exp (-(x ^ 2) / 2)) (by fun_prop)
    (fun _ => (exp_pos _).le) ?_).1.div_const _
  intro x _
  exact exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 1)])

theorem common_integrable (a : ℝ) :
    IntegrableOn (fun x : ℝ => exp (-(x ^ 2)) / √π) (Ici a) := by
  refine (majorant a 1 (fun x => exp (-(x ^ 2))) (by fun_prop)
    (fun _ => (exp_pos _).le) ?_).1.div_const _
  intro x _
  exact exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 1), sq_nonneg x])

theorem upper_nonneg (a : ℝ) : 0 ≤ Tail.upper a :=
  integral_nonneg fun _ => div_nonneg (exp_pos _).le (sqrt_nonneg _)

theorem common_nonneg (a : ℝ) : 0 ≤ Tail.common a :=
  integral_nonneg fun _ => div_nonneg (exp_pos _).le (sqrt_nonneg _)

variable {a : ℝ}

/-- The mass of the interval from a to a + 1 dominates its smallest density. -/
theorem upper_lower (ha : 0 ≤ a) : c * exp (-((a + 1)^2) / 2) ≤ Tail.upper a := by
  have hi := upper_integrable a
  have hs : Ioc a (a + 1) ⊆ Ici a := fun _ hx => hx.1.le
  have h := setIntegral_ge_of_const_le_real (c := c * exp (-((a + 1)^2) / 2))
    measurableSet_Ioc (by simp [Real.volume_Ioc]) (by
      intro x hx
      rw [c, one_div, inv_mul_eq_div]
      apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
      exact exp_le_exp.mpr (by nlinarith [hx.1, hx.2]))
    (hi.mono_set hs)
  rw [Real.volume_real_Ioc_of_le (by linarith : a ≤ a + 1), add_sub_cancel_left, mul_one] at h
  exact h.trans (setIntegral_mono_set hi
    (Eventually.of_forall fun _ => div_nonneg (exp_pos _).le (sqrt_nonneg _))
    (Eventually.of_forall fun _ hx => hs hx))

/-- The variance-one-half tail decays at least as fast as exp (−a²). -/
theorem common_upper (ha : 1 ≤ a) : Tail.common a ≤ exp (-(a^2)) := by
  have hp := Real.sin_lt (show 0 < π / 6 by positivity)
  rw [sin_pi_div_six] at hp
  have hs : 1 ≤ √π := by nlinarith [sq_sqrt pi_pos.le, sqrt_nonneg π]
  have h := (majorant a (a - a^2) (fun x => exp (-(x ^ 2))) (by fun_prop)
    (fun _ => (exp_pos _).le) (by
      intro x hx
      have hm := mul_nonneg (sub_nonneg.mpr hx.le) (show 0 ≤ x + a - 1 by linarith)
      exact exp_le_exp.mpr (by nlinarith))).2
  rw [show a - a^2 - a = -(a^2) by ring] at h
  rw [Tail.common, integral_div, div_le_iff₀ (by positivity : 0 < √π)]
  exact h.trans (le_mul_of_one_le_right (exp_pos _).le hs)

#print axioms c_pos
#print axioms upper_integrable
#print axioms common_integrable
#print axioms upper_nonneg
#print axioms common_nonneg
#print axioms upper_lower
#print axioms common_upper
end Gaussian.Normal
