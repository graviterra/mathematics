import TetraStereo.Combinatorics.GridMetricFlag
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Integrating a threshold comparison

A finite interval of thresholds gives exactly the clipped score plus a
constant. The constants cancel when the means agree, even for signed tests.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory Set Replication
open scoped Topology
noncomputable section

def clip (n : ℕ) (t : ℝ) : ℝ := max (min t n) (-(n:ℝ))

lemma clip_bound (n : ℕ) (t : ℝ) : |clip n t| ≤ |t| := by
  have h := Nat.cast_nonneg (α := ℝ) n
  exact abs_le.mpr ⟨(le_min (neg_le.mp (neg_le_abs t)) ((neg_nonpos.mpr (abs_nonneg t)).trans h)).trans
    (le_max_left _ _), max_le (min_le_of_left_le (le_abs_self t))
      ((neg_nonpos.mpr h).trans (abs_nonneg _))⟩

lemma clip_lim (t : ℝ) : Tendsto (fun n => clip n t) atTop (𝓝 t) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |t|)] with n hn
  obtain ⟨lo,hi⟩ := abs_le.mp hn
  simp [clip,min_eq_left hi,max_eq_left lo]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (x y : Ω → ℝ)

def sectionMean (a : ℝ) := ∫ z in {z | a ≤ x z}, y z ∂μ

def clippedMean (n : ℕ) :=
  (∫ a in Icc (-(n:ℝ)) (n:ℝ), sectionMean μ x y a) - n * ∫ z, y z ∂μ

lemma section_eq (mx : Measurable x) (iy : Integrable y μ) (n : ℕ) :
    IntegrableOn (sectionMean μ x y) (Icc (-(n:ℝ)) (n:ℝ)) ∧
    clippedMean μ x y n = ∫ z, clip n (x z) * y z ∂μ := by
  let d := volume.restrict (Icc (-(n:ℝ)) (n:ℝ))
  let F (a : ℝ) (z : Ω) := if a ≤ x z then y z else 0
  have sf (a : ℝ) : sectionMean μ x y a = ∫ z, F a z ∂μ := by
    rw [sectionMean, ← integral_indicator (measurableSet_le measurable_const mx)]
    rfl
  have df (z : Ω) : (∫ a, F a z ∂d) = (clip n (x z)+n) * y z := by
    have e : (Iic (x z)) ∩ Icc (-(n:ℝ)) n = Icc (-(n:ℝ)) (min (x z) n) := by
      ext; simp; tauto
    change (∫ a, (Iic (x z)).indicator (fun _ => y z) a ∂d) = _
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
      measureReal_restrict_apply measurableSet_Iic, e, Real.volume_real_Icc]
    congr 1
    rw [clip, ← max_add_add_right, neg_add_cancel, sub_neg_eq_add]
  have f : Integrable (Function.uncurry F) (d.prod μ) := by
    have hd : IsFiniteMeasure d := by unfold d; infer_instance
    have hi : Integrable (fun p : ℝ × Ω => y p.2) (d.prod μ) := by
      simpa only [one_mul] using (integrable_const (μ := d) (1:ℝ)).mul_prod iy
    exact hi.indicator (measurableSet_le measurable_fst (mx.comp measurable_snd))
  have k := f.integral_prod_right
  change Integrable (fun z => ∫ a, F a z ∂d) μ at k
  simp_rw [df,add_mul] at k
  have h : Integrable (fun z => clip n (x z) * y z) μ :=
    (integrable_add_iff_integrable_left (iy.const_mul (n:ℝ))).mp k
  have i : Integrable (sectionMean μ x y) d := by
    rw [funext sf]
    exact f.integral_prod_left
  refine ⟨i,?_⟩
  unfold clippedMean
  rw [funext sf,integral_integral_swap f]
  change (∫ z, ∫ a, F a z ∂d ∂μ) - _ = _
  simp_rw [df,add_mul]
  rw [integral_add h (iy.const_mul _), integral_const_mul, add_sub_cancel_right]


lemma clippedLim (mx : Measurable x) (my : Measurable y)
    (ix : MemLp x 2 μ) (iy : MemLp y 2 μ) :
    Tendsto (clippedMean μ x y) atTop (𝓝 (∫ z, x z * y z ∂μ)) := by
  have e : clippedMean μ x y = fun n => ∫ z, clip n (x z) * y z ∂μ :=
    funext fun n => (section_eq μ x y mx (iy.integrable (by norm_num)) n).2
  rw [e]
  apply tendsto_integral_of_dominated_convergence (fun z => |x z*y z|)
  · intro n
    have m : Measurable (fun z => clip n (x z)) := by unfold clip; fun_prop
    exact (m.mul my).aestronglyMeasurable
  · exact (ix.integrable_mul iy).abs
  · exact fun n => ae_of_all μ fun z => by
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (clip_bound _ _) (abs_nonneg _)
  · exact ae_of_all μ fun z => (clip_lim _).mul_const (y z)

omit [IsProbabilityMeasure μ] in
lemma section_const (a : ℝ) :
    sectionMean μ x (fun _ => 1) a = μ.real {z | a ≤ x z} := by
  rw [sectionMean, setIntegral_const, smul_eq_mul, mul_one]

variable {μ x y} {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {w : Ω' → ℝ}

theorem stochastic (mx : Measurable x) (mw : Measurable w)
    (ix : MemLp x 2 μ) (iw : MemLp w 2 ν)
    (h : ∀ a, μ.real {z | a ≤ x z} ≤ ν.real {z | a ≤ w z}) :
    (∫ z, x z ∂μ) ≤ ∫ z, w z ∂ν := by
  have hx := clippedLim μ x (fun _ => 1) mx measurable_const ix (memLp_const 1)
  have hw := clippedLim ν w (fun _ => 1) mw measurable_const iw (memLp_const 1)
  simp only [mul_one] at hx hw
  apply le_of_tendsto_of_tendsto hx hw
  refine Eventually.of_forall fun n => ?_
  unfold clippedMean
  rw [integral_const,integral_const,probReal_univ,probReal_univ]
  apply sub_le_sub _ le_rfl
  apply integral_mono (section_eq μ x _ mx (integrable_const 1) n).1
    (section_eq ν w _ mw (integrable_const 1) n).1
  intro a
  rw [section_const,section_const]
  exact h a

theorem mean_eq (mx : Measurable x) (mw : Measurable w)
    (ix : MemLp x 2 μ) (iw : MemLp w 2 ν)
    (h : ∀ a, μ.real {z | a ≤ x z} = ν.real {z | a ≤ w z}) :
    (∫ z, x z ∂μ) = ∫ z, w z ∂ν :=
  le_antisymm (stochastic mx mw ix iw (fun a => (h a).le))
    (stochastic mw mx iw ix (fun a => (h a).ge))

theorem crossCompare (α β γ : Measure Plane)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure γ]
    (a₁ : MemLp Prod.fst 2 α) (a₂ : MemLp Prod.snd 2 α)
    (b₁ : MemLp Prod.fst 2 β) (b₂ : MemLp Prod.snd 2 β)
    (c₁ : MemLp Prod.fst 2 γ) (c₂ : MemLp Prod.snd 2 γ)
    (eq : (∫ z, z.2 ∂α) + (∫ z, z.2 ∂β) = (∫ z, z.2 ∂γ))
    (dom : ∀ t, sectionMean α Prod.fst Prod.snd t + sectionMean β Prod.fst Prod.snd t ≤
        sectionMean γ Prod.fst Prod.snd t) :
    (∫ z, z.1*z.2 ∂α) + (∫ z, z.1*z.2 ∂β) ≤ (∫ z, z.1*z.2 ∂γ) := by
  apply le_of_tendsto_of_tendsto
    ((clippedLim _ _ _ measurable_fst measurable_snd a₁ a₂).add
      (clippedLim _ _ _ measurable_fst measurable_snd b₁ b₂))
    (clippedLim _ _ _ measurable_fst measurable_snd c₁ c₂)
  refine Eventually.of_forall fun n => ?_
  have ha := (section_eq _ _ _ measurable_fst (a₂.integrable (by norm_num)) n).1
  have hb := (section_eq _ _ _ measurable_fst (b₂.integrable (by norm_num)) n).1
  have hc := (section_eq _ _ _ measurable_fst (c₂.integrable (by norm_num)) n).1
  have h := integral_mono (ha.add hb) hc dom
  simp only [Pi.add_apply, integral_add ha hb] at h
  dsimp only [clippedMean]
  rw [← eq, mul_add]
  linarith

#print axioms stochastic
#print axioms crossCompare

end
end Graviterra.GridMetric
