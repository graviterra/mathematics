import TetraStereo.Combinatorics.AlphabetFlag
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! From joint score laws to actual ranks of cuts. Only the first
marginal needs to be nondegenerate. No independence of the two flags
being compared is assumed. -/
namespace Graviterra.Alphabet
open Real MeasureTheory Set
open scoped symmDiff
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Symmetric rank distance read from the two marginals and joint tail. -/
def cutLoss (μ : Measure Ω) (X Y : Ω → ℝ) (a : ℝ) : ℝ :=
  μ.real {z | a ≤ X z} + μ.real {z | a ≤ Y z} - 2 * μ.real {z | a ≤ X z ∧ a ≤ Y z}

theorem cutLoss_eq {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y) (a : ℝ) :
    cutLoss μ X Y a = μ.real ({z | a ≤ X z} ∆ {z | a ≤ Y z}) := by
  let S := {z | a ≤ X z}
  let T := {z | a ≤ Y z}
  have hs : MeasurableSet S := measurableSet_le measurable_const hx
  have ht : MeasurableSet T := measurableSet_le measurable_const hy
  change μ.real S + μ.real T - 2 * μ.real (S ∩ T) = μ.real (S ∆ T)
  rw [measureReal_symmDiff_eq hs ht]
  have p := measureReal_inter_add_diff (μ := μ) (s := S) ht
  have q := measureReal_inter_add_diff (μ := μ) (s := T) hs
  rw [inter_comm T S] at q
  linarith

theorem intervalCut {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hs : Integrable (fun z => (X z - Y z)^2) μ) (a : ℝ) {e : ℝ} (he : 0 < e) :
    cutLoss μ X Y a ≤ μ.real (X ⁻¹' Icc (a-e) (a+e)) +
      (∫ z, (X z - Y z)^2 ∂μ) / e^2 := by
  rw [cutLoss_eq hx hy]
  have inc : ({z | a ≤ X z} ∆ {z | a ≤ Y z}) ⊆
      (X ⁻¹' Icc (a-e) (a+e)) ∪ {z | e^2 ≤ (X z - Y z)^2} := by
    intro z hz
    change (_ ∧ ¬ _) ∨ (_ ∧ ¬ _) at hz
    rcases hz with ⟨h,k⟩|⟨h,k⟩
    · change a ≤ X z at h
      change ¬ a ≤ Y z at k
      by_cases b : X z ≤ a + e
      · exact Or.inl ⟨by change a-e ≤ X z; linarith,b⟩
      · exact Or.inr (pow_le_pow_left₀ he.le (by linarith : e ≤ X z - Y z) 2)
    · change a ≤ Y z at h
      change ¬ a ≤ X z at k
      by_cases b : a-e ≤ X z
      · exact Or.inl ⟨b,by change X z ≤ a+e; linarith⟩
      · right
        change e^2 ≤ (X z - Y z)^2
        rw [← neg_sq (X z - Y z)]
        exact pow_le_pow_left₀ he.le (by linarith) _
  refine (measureReal_mono inc).trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add le_rfl
  rw [le_div_iff₀' (by positivity)]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hs _

/-- A marginal given by a bounded density on the window suffices. -/
theorem densityCut {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hs : Integrable (fun z => (X z - Y z)^2) μ) (a : ℝ) {e : ℝ} (he : 0 < e)
    (f : ℝ → ℝ) {C : ℝ}
    (law : μ.real (X ⁻¹' Icc (a-e) (a+e)) = ∫ x in Icc (a-e) (a+e), f x)
    (bound : ∀ x, ‖f x‖ ≤ C) :
    cutLoss μ X Y a ≤ 2 * C * e + (∫ z, (X z - Y z)^2 ∂μ) / e^2 := by
  refine (intervalCut hx hy hs a he).trans (add_le_add ?_ le_rfl)
  rw [law]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Icc (a-e) (a+e)) (f := f) measure_Icc_lt_top (fun x _ => bound x)
  rw [Real.norm_eq_abs,Real.volume_real_Icc_of_le (by linarith : a-e ≤ a+e)] at h
  exact (le_abs_self _).trans (h.trans_eq (by ring))

/-- Gaussian first marginal with a uniform bound C on its peak. The
second score can be singular. The zero path has identically zero loss
when compared to itself and needs no density estimate. -/
theorem gaussianStep {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hs : Integrable (fun z => (X z - Y z)^2) μ) (a m : ℝ) {v peak C : ℝ}
    (hv : 0 < v) (hp : 0 ≤ peak) (hc : peak ≤ C)
    (law : ∀ s t, μ.real (X ⁻¹' Icc s t) =
      ∫ x in Icc s t, peak * exp (-(x-m)^2 / (2*v)))
    {k : ℕ} {V T : ℝ}
    (metric : (∫ z, (X z - Y z)^2 ∂μ) ≤ 2 * V * T^2 / √((2^k:ℕ):ℝ)) :
    cutLoss μ X Y a ≤ (2 * C + 2 * V * T^2) * rate^k := by
  apply cutStep metric
  refine densityCut hx hy hs a (pow_pos rate_pos _) _ (law _ _) ?_
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : exp (-(x-m)^2 / (2*v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  exact (mul_le_of_le_one_right hp h).trans hc

theorem sameCut (μ : Measure Ω) (X : Ω → ℝ) (a : ℝ) :
    cutLoss μ X X a = 0 := by simp [cutLoss,two_mul]

#print axioms intervalCut
#print axioms densityCut
#print axioms gaussianStep
#print axioms sameCut
end
end Graviterra.Alphabet
