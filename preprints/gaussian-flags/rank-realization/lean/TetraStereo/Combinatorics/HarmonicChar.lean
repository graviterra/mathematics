import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A Gaussian approximation for independent weighted sums

Match the value and the first two derivatives of a characteristic function at
zero to the Gaussian with the same moments. The Taylor error is controlled
uniformly by the sum of squared weights, with no third moment or logarithm.
-/
noncomputable section
namespace Graviterra.Harmonic
open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology NNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ≥0}

structure Moments (μ : Measure ℝ) (v : ℝ≥0) : Prop where
  square : MemLp id 2 μ
  mean : (∫ x, x ∂μ) = 0
  second : (∫ x, x ^ 2 ∂μ) = (v:ℝ)

private def phase (t x : ℝ) : ℂ := cexp ((↑(t*x) : ℂ) * I)
private lemma unitPhase (t x : ℝ) : ‖phase t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma phaseDeriv (t x : ℝ) :
    HasDerivAt (fun s => phase s x) (phase t x * (x * I)) t := by
  simpa only [one_mul] using (((hasDerivAt_id' t).mul_const x).ofReal_comp.mul_const I).cexp

private def ψ (μ : Measure ℝ) (t : ℝ) : ℂ := ∫ x, phase t x * (x * I) ∂μ

omit [IsProbabilityMeasure μ] in
private lemma ψzero (h : Moments μ v) : ψ μ 0 = 0 := by
  simp only [ψ, phase, zero_mul, ofReal_zero, Complex.exp_zero, one_mul]
  rw [integral_mul_const, integral_complex_ofReal, h.mean]
  simp

private lemma φderiv (h : Moments μ v) (t : ℝ) :
    HasDerivAt (charFun μ) (ψ μ t) t := by
  have eq : charFun μ = fun t => ∫ x, phase t x ∂μ := by
    ext s
    simp [charFun_apply_real, phase]
  rw [eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := phase) (F' := fun t x => phase t x * (x * I))
    (bound := fun x => ‖x‖) (s := Set.univ) Filter.univ_mem ?_ ?_ ?_ ?_
    (h.square.integrable (by norm_num)).norm ?_).2
  · exact Eventually.of_forall fun _ => by unfold phase; fun_prop
  · exact (integrable_const (1 : ℝ)).mono (by unfold phase; fun_prop)
      (Eventually.of_forall fun _ => by rw [unitPhase, norm_one])
  · unfold phase
    fun_prop
  · exact Eventually.of_forall fun x t _ => by
      simp only [norm_mul, unitPhase, norm_real, Complex.norm_I, mul_one, one_mul, le_refl]
  · exact Eventually.of_forall fun x t _ => phaseDeriv t x

private lemma ψderiv (h : Moments μ v) : HasDerivAt (ψ μ) (-(v:ℂ)) 0 := by
  have d : HasDerivAt (ψ μ) (∫ x, phase 0 x * (x * I) * (x * I) ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x => phase t x * (x * I))
      (F' := fun t x => phase t x * (x * I) * (x * I))
      (s := Set.univ) Filter.univ_mem ?_ ?_ ?_ ?_ h.square.integrable_sq ?_).2
    · exact Eventually.of_forall fun _ => by unfold phase; fun_prop
    · refine (h.square.integrable (by norm_num)).norm.mono (by unfold phase; fun_prop)
        (Eventually.of_forall fun x => ?_)
      simp only [norm_mul, unitPhase, norm_real, Complex.norm_I, one_mul, mul_one,
        norm_norm, id_eq, le_refl]
    · unfold phase
      fun_prop
    · exact Eventually.of_forall fun x t _ => by
        simp only [norm_mul, unitPhase, norm_real, Complex.norm_I, one_mul, mul_one,
          ← sq, Real.norm_eq_abs, sq_abs, id_eq, le_refl]
    · exact Eventually.of_forall fun x t _ => (phaseDeriv t x).mul_const _
  convert d using 1
  rw [← h.second, ← integral_complex_ofReal, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp [phase, ← sq, mul_pow, Complex.I_sq]

private def g (v : ℝ≥0) (t : ℝ) := cexp (-(v:ℂ) * t^2 / 2)

private lemma g_eq (v : ℝ≥0) (t : ℝ) : g v t = charFun (gaussianReal 0 v) t := by
  simp [g, charFun_gaussianReal, neg_div]

private lemma gderiv (v : ℝ≥0) (t : ℝ) :
    HasDerivAt (g v) (-(v:ℂ) * t * g v t) t := by
  have d := (((hasDerivAt_id' t).ofReal_comp.pow 2).const_mul (-(v:ℂ))).div_const 2
  convert d.cexp using 1
  simp [g]
  ring

private lemma secondFlat {f d : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (d t) t)
    (hd : HasDerivAt d 0 0) (hf0 : f 0 = 0) (hd0 : d 0 = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ‖f t‖ ≤ ε * t^2 := by
  have h := (hasDerivAt_iff_isLittleO.mp hd).def he
  simp only [hd0, sub_zero, smul_zero] at h
  obtain ⟨δ, hδ, le⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ, hδ, fun t ht => ?_⟩
  let s := Metric.closedBall (0:ℝ) |t|
  have bound (x : ℝ) (hx : x ∈ s) : ‖d x‖ ≤ ε * |t| := by
    have u : dist x 0 ≤ |t| := hx
    refine (le (u.trans_lt ht)).trans (mul_le_mul_of_nonneg_left ?_ he.le)
    simpa only [dist_zero_right] using u
  have z : (0:ℝ) ∈ s := Metric.mem_closedBall_self (abs_nonneg _)
  have p : t ∈ s := by simp [s, Metric.mem_closedBall, Real.norm_eq_abs]
  have out := (convex_closedBall (0:ℝ) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hf x).hasDerivWithinAt) bound z p
  simpa only [hf0, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] using out

theorem localError (h : Moments μ v) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      ‖charFun μ t - charFun (gaussianReal 0 v) t‖ ≤ ε * t^2 := by
  let d (t : ℝ) := -(v:ℂ) * t * g v t
  have gd : HasDerivAt d (-(v:ℂ)) 0 := by
    convert (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (-(v:ℂ))).mul (gderiv v 0)) using 1
    simp [g]
  have flat : HasDerivAt (fun x => ψ μ x - d x) 0 0 := by
    simpa only [sub_self] using (ψderiv h).sub gd
  simp_rw [← g_eq]
  exact secondFlat (fun x => (φderiv h x).sub (gderiv v x)) flat (by simp [g])
    (by simp [ψzero h]) he


private theorem prodError {ι : Type*} {f g : ι → ℂ}
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) (s : Finset ι) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have p : ‖∏ j ∈ s, f j‖ ≤ 1 := (s.norm_prod_le f).trans
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hf j))
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
        (f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) p
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans ih

variable {ι : Type*} [Fintype ι]

private lemma sumMeas (w : ι → ℝ) : Measurable (fun x : ι → ℝ => ∑ i, w i * x i) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

/-- The exact product measure models all independent copies in a row. -/
def row (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : ι → ℝ) : ProbabilityMeasure ℝ :=
  ⟨(Measure.pi (fun _ : ι => μ)).map (fun x => ∑ i, w i * x i),
    Measure.isProbabilityMeasure_map (sumMeas w).aemeasurable⟩

theorem rowChar (w : ι → ℝ) (t : ℝ) :
    charFun (row μ w : Measure ℝ) t = ∏ i, charFun μ (w i * t) := by
  change charFun ((Measure.pi (fun _ : ι => μ)).map (fun x => ∑ i, w i * x i)) t = _
  rw [charFun_apply_real, integral_map (sumMeas w).aemeasurable (by fun_prop)]
  simp_rw [charFun_apply_real]
  rw [← integral_fintype_prod_eq_prod (fun (i : ι) (x : ℝ) =>
      cexp (↑(w i*t) * (x:ℂ) * I)) (μ := fun _ => μ)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← Complex.exp_sum, ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  exact congrArg cexp (Finset.sum_congr rfl fun i _ => by push_cast; ring)

theorem gaussianRow (w : ι → ℝ) (unit : ∑ i, (w i)^2 = 1) (t : ℝ) :
    (∏ i, charFun (gaussianReal 0 v) (w i * t)) = charFun (gaussianReal 0 v) t := by
  simp_rw [← g_eq, g]
  rw [← Complex.exp_sum]
  apply congrArg cexp
  calc
    _ = ∑ i, ↑((w i)^2) * (-(v:ℂ) * t^2 / 2) := Finset.sum_congr rfl fun i _ => by
      push_cast
      ring
    _ = _ := by rw [← Finset.sum_mul, ← ofReal_sum, unit, ofReal_one, one_mul]

/-- The same local estimate works for every row length. -/
theorem rowError (h : Moments μ v) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ι : Type) [Fintype ι] (w : ι → ℝ), (∑ i, (w i)^2 = 1) →
      ∀ t : ℝ, (∀ i, |w i * t| < δ) →
        ‖charFun (row μ w : Measure ℝ) t - charFun (gaussianReal 0 v) t‖ ≤ ε * t^2 := by
  obtain ⟨δ, hp, l⟩ := localError h he
  refine ⟨δ, hp, fun α _ w unit t ht => ?_⟩
  rw [rowChar, ← gaussianRow w unit]
  refine (prodError (fun i => norm_charFun_le_one _) (fun i => norm_charFun_le_one _) _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => l _ (ht i)).trans ?_
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, ← Finset.sum_mul, unit, one_mul]

/-- Characteristic convergence for every infinitesimal triangular array of unit norm. -/
theorem infinitesimal (h : Moments μ v) {α : ℕ → Type} [∀ n, Fintype (α n)]
    (w : ∀ n, α n → ℝ) (unit : ∀ n, ∑ i, (w n i)^2 = 1)
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ i, |w n i| < δ) (t : ℝ) :
    Tendsto (fun n => charFun (row μ (w n) : Measure ℝ) t) atTop
      (𝓝 (charFun (gaussianReal 0 v) t)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, b⟩ := rowError h (show 0 < ε / (t^2+1) by positivity)
  filter_upwards [small (δ / (|t|+1)) (by positivity)] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (b _ _ (unit n) t (fun i => ?_)) ?_
  · have c := (lt_div_iff₀ (by positivity : 0 < |t|+1)).mp (hn i)
    rw [abs_mul]
    linarith [abs_nonneg (w n i)]
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < t^2 + 1)]
    linarith

end Graviterra.Harmonic
#print axioms Graviterra.Harmonic.localError
#print axioms Graviterra.Harmonic.rowChar
#print axioms Graviterra.Harmonic.rowError
#print axioms Graviterra.Harmonic.infinitesimal
