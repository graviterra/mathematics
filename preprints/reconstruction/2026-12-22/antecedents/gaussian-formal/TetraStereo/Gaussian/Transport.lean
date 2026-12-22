import TetraStereo.Gaussian.Product
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The comparison for all truncation depths controls a quadratic
transport cost. No joint law for the marked *input* flags is used. -/
noncomputable section
open MeasureTheory Filter Topology Set
namespace Gaussian.Transport

def wedge (x y a : ℝ) := (Ioc x y).indicator (fun z => z-x) a
def test (x y a b : ℝ) :=
  (if a ≤ y then a-b else 0) - (max (x-b) 0 - max (x-a) 0)

lemma nonneg (x y a : ℝ) : 0 ≤ wedge x y a := by
  unfold wedge
  exact indicator_nonneg (fun z hz => sub_nonneg.mpr hz.1.le) _

lemma area (x y : ℝ) (h : x ≤ y) :
    ∫ a, wedge x y a = (y-x)^2/2 := by
  unfold wedge
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        intervalIntegral.intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  simp
  ring

lemma ordinate {x y a b : ℝ} (hb : b ≤ a) (low : y < a → x ≤ b)
    (high : a ≤ y → b ≤ x) : test x y a b = wedge x y a := by
  unfold wedge test
  by_cases hy : a ≤ y
  · have hx := high hy
    rw [if_pos hy, max_eq_left (sub_nonneg.mpr hx)]
    by_cases ha : x < a
    · rw [indicator_of_mem (show a ∈ Ioc x y from ⟨ha,hy⟩), max_eq_right (by linarith : x-a ≤ 0)]
      ring
    · rw [indicator_of_notMem (show a ∉ Ioc x y from fun h => ha h.1),
        max_eq_left (sub_nonneg.mpr (le_of_not_gt ha))]
      ring
  · have hx := low (lt_of_not_ge hy)
    rw [if_neg hy, indicator_of_notMem (show a ∉ Ioc x y from fun h => hy h.2),
      max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr (hx.trans hb))]
    ring

variable {Ω : Type*} [LinearOrder Ω] {x y : Ω → ℝ}

theorem separating_level (mx : Monotone x) (my : Monotone y)
    {a : ℝ} (h : ∃ z, y z < a) (xy : ∀ z, x z ≤ y z) :
    ∃ b ≤ a, ∀ z, test (x z) (y z) a b = wedge (x z) (y z) a := by
  let B := x '' {z | y z < a}
  have ha : a ∈ upperBounds B := by
    rintro _ ⟨z,hz,rfl⟩
    exact (xy z).trans (le_of_lt hz)
  obtain ⟨z,hz⟩ := h
  have ne : B.Nonempty := ⟨x z, z,hz,rfl⟩
  have bound := csSup_le ne ha
  refine ⟨sSup B,bound,fun w => ordinate bound ?_ ?_⟩
  · intro hw
    exact le_csSup ⟨a,ha⟩ ⟨w,hw,rfl⟩
  · intro hw
    apply csSup_le ne
    rintro _ ⟨u,hu,rfl⟩
    exact mx (le_of_not_gt (fun hwu => (lt_of_lt_of_le hu hw).not_ge (my hwu.le)))

lemma test_bound {u v a b : ℝ} (ha : a ≤ v) (hb : b ≤ a) :
    ‖test u v a b‖ ≤ |a-u| := by
  unfold test
  rw [if_pos ha, Real.norm_eq_abs, abs_le]
  rcases le_total a u with hu | hu
  · rw [max_eq_left (sub_nonneg.mpr (hb.trans hu)), max_eq_left (sub_nonneg.mpr hu),
      abs_of_nonpos (sub_nonpos.mpr hu)]
    constructor <;> linarith
  · rw [max_eq_right (sub_nonpos.mpr hu), abs_of_nonneg (sub_nonneg.mpr hu)]
    rcases le_total b u with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      constructor <;> linarith
    · rw [max_eq_right (sub_nonpos.mpr h)]
      constructor <;> linarith

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {t : ℝ}

/-- If the lower slice is empty, the separating level may be at minus infinity.
Finite truncations converge under the integrable bound `|a - x|`. -/
theorem level_bound (mx : Monotone x) (my : Monotone y) (xy : ∀ z, x z ≤ y z)
    (hx : Measurable x) (ix : Integrable x μ) {a d : ℝ}
    (cost : ∀ b ≤ a, t * (∫ z, test (x z) (y z) a b ∂μ) ≤ d) :
    t * (∫ z, wedge (x z) (y z) a ∂μ) ≤ d := by
  by_cases h : ∃ z, y z < a
  · obtain ⟨b,hb,e⟩ := separating_level mx my h xy
    simpa only [e] using cost b hb
  push Not at h
  let F := fun (n : ℕ) (z : Ω) => test (x z) (y z) a (a - n)
  have hlim : Tendsto (fun n => ∫ z, F n z ∂μ) atTop
      (𝓝 (∫ z, wedge (x z) (y z) a ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |a - x z|) ?_
      ((integrable_const a).sub ix).abs ?_ ?_
    · intro n
      simp only [F, test, if_pos (h _)]
      exact (measurable_const.sub (((hx.sub measurable_const).max measurable_const).sub
        ((hx.sub measurable_const).max measurable_const))).aestronglyMeasurable
    · exact fun n => ae_of_all μ fun z => test_bound (h z) (sub_le_self _ (Nat.cast_nonneg n))
    · refine ae_of_all μ fun z => tendsto_const_nhds.congr' ?_
      obtain ⟨N,hN⟩ := exists_nat_gt (a - x z)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      exact (ordinate (sub_le_self _ (Nat.cast_nonneg n))
        (fun hy => False.elim ((h z).not_gt hy)) (fun _ => by linarith)).symm
  exact le_of_tendsto' (hlim.const_mul t) fun n => cost _ (sub_le_self _ (Nat.cast_nonneg n))

omit [LinearOrder Ω] in
lemma wedge_measurable (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun p : Ω × ℝ => wedge (x p.1) (y p.1) p.2) := by
  let s := {p : Ω × ℝ | x p.1 < p.2} ∩ {p : Ω × ℝ | p.2 ≤ y p.1}
  have hs : MeasurableSet s := (measurableSet_lt (hx.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hy.comp measurable_fst))
  have eq : (fun p : Ω × ℝ => wedge (x p.1) (y p.1) p.2) =
      s.indicator (fun p => p.2 - x p.1) := by
    funext p
    by_cases h : p.2 ∈ Ioc (x p.1) (y p.1)
    · rw [wedge, indicator_of_mem h, indicator_of_mem (show p ∈ s from h)]
    · rw [wedge, indicator_of_notMem h, indicator_of_notMem (show p ∉ s from h)]
  rw [eq]
  exact (measurable_snd.sub (hx.comp measurable_fst)).indicator hs

omit [LinearOrder Ω] [IsFiniteMeasure μ] in
lemma wedge_integrable (xy : ∀ z, x z ≤ y z) (hx : Measurable x) (hy : Measurable y)
    (iq : Integrable (fun z => (y z - x z)^2) μ) :
    Integrable (Function.uncurry fun z a => wedge (x z) (y z) a) (μ.prod volume) := by
  refine (integrable_prod_iff (wedge_measurable hx hy).aestronglyMeasurable).2 ⟨?_, ?_⟩
  · refine ae_of_all μ fun z => ?_
    change Integrable ((Ioc (x z) (y z)).indicator (fun a => a - x z)) volume
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (continuous_id.sub continuous_const).integrableOn_Ioc
  · refine (iq.div_const 2).congr (ae_of_all μ fun z => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (nonneg _ _ _), area _ _ (xy z)]

/-- All truncation depths at each threshold control the mean squared
displacement of the two ordered profiles. -/
theorem transport_bound (mx : Monotone x) (my : Monotone y) (xy : ∀ z, x z ≤ y z)
    (hx : Measurable x) (hy : Measurable y) (ix : Integrable x μ)
    (iq : Integrable (fun z => (y z - x z)^2) μ)
    {D : ℝ → ℝ} (id : Integrable D)
    (cost : ∀ a b : ℝ, b ≤ a → t * (∫ z, test (x z) (y z) a b ∂μ) ≤ D a) :
    t * (∫ z, (y z - x z)^2 ∂μ) / 2 ≤ ∫ a, D a := by
  have iw := wedge_integrable xy hx hy iq
  have h := integral_mono (iw.integral_prod_right.const_mul t) id
    (fun a => level_bound mx my xy hx ix (cost a))
  change (∫ a, t * (∫ z, wedge (x z) (y z) a ∂μ)) ≤ _ at h
  rw [integral_const_mul, ← integral_integral_swap iw] at h
  simp only [area _ _ (xy _), integral_div] at h
  rwa [mul_div_assoc]

#print axioms level_bound
#print axioms transport_bound
end Gaussian.Transport

