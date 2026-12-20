import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
A probability law of finite second moment that agrees with the normalized
convolution of two copies is Gaussian. No limit theorem or nondegeneracy
assumption is needed. We work on one linear projection at a time.
For c = 1/√2, the characteristic identity f(t) = f(ct)² forces the ODE
f'(t) = −vt f(t) by iteration and the derivative of f' at zero. The argument
also applies to zero variance and forces centering without assuming it.
-/
noncomputable section
namespace Graviterra.Replication
open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology

/-- Differentiate a single replication. The derivative at zero is forced to vanish. -/
private theorem differentiate {f g : ℝ → ℂ} {c : ℝ}
    (h0 : f 0 = 1) (hc : 2 * c ^ 2 = 1)
    (hd : ∀ t, HasDerivAt f (g t) t)
    (rep : ∀ t, f t = f (c*t) ^ 2) :
    (∀ t, g t = 2 * c * f (c*t) * g (c*t)) ∧ g 0 = 0 := by
  have eq (t : ℝ) : g t = 2 * c * f (c*t) * g (c*t) := by
    have d : HasDerivAt (fun x : ℝ => c*x) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    have p := ((hd (c*t)).scomp t d).pow 2
    change HasDerivAt (fun x => f (c*x) ^ 2) _ t at p
    rw [← show f = fun x => f (c*x) ^ 2 from funext rep] at p
    apply (hd t).unique
    convert p using 1
    simp [real_smul]
    ring
  refine ⟨eq, ?_⟩
  have h := eq 0
  rw [mul_zero, h0, mul_one] at h
  have ne : 1 - 2 * (c : ℂ) ≠ 0 := by
    have : 1 - 2 * c ≠ 0 := by
      intro e
      nlinarith [congrArg (fun x : ℝ => x ^ 2) e]
    exact_mod_cast this
  apply (mul_eq_zero.mp (show (1-2*(c : ℂ)) * g 0 = 0 by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact h)).resolve_left ne

/-- Iterating the derivative identity avoids ever dividing by a characteristic value. -/
private theorem ode {f g : ℝ → ℂ} {c v : ℝ}
    (hc : 0 < c) (hlt : c < 1) (hs : 2 * c ^ 2 = 1)
    (h0 : f 0 = 1) (hd : ∀ t, HasDerivAt f (g t) t)
    (hdd : HasDerivAt g (-(v : ℂ)) 0)
    (rep : ∀ t, f t = f (c*t) ^ 2) (t : ℝ) :
    g t = -(v : ℂ) * t * f t := by
  obtain ⟨eq, hz⟩ := differentiate h0 hs hd rep
  have hc' : 2 * (c : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have iter (n : ℕ) (a : ℝ) :
      g a * f (c^n*a) = (a : ℂ) * f a * slope g 0 (c^n*a) := by
    induction n generalizing a with
    | zero =>
      rw [pow_zero, one_mul, slope_def_module, sub_zero, hz, sub_zero, real_smul,
        Complex.ofReal_inv]
      by_cases h : a = 0
      · simp [h, hz]
      · have : (a : ℂ) ≠ 0 := by exact_mod_cast h
        field_simp
    | succ n ih =>
      rw [pow_succ, mul_assoc (c^n) c a, eq a, mul_assoc _ (g (c*a)), ih (c*a),
        rep a, Complex.ofReal_mul]
      calc
        _ = (2 * (c : ℂ)^2) * (a * f (c*a)^2 * slope g 0 (c^n*(c*a))) := by ring
        _ = _ := by rw [hc', one_mul]
  by_cases ht : t = 0
  · simp [ht, hz]
  have lim : Tendsto (fun n : ℕ => c^n*t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hlt).mul_const t
  have lim' : Tendsto (fun n : ℕ => c^n*t) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, Eventually.of_forall fun n =>
      mul_ne_zero (pow_ne_zero n hc.ne') ht⟩
  have h₁ := ((hd 0).continuousAt.tendsto.comp lim).const_mul (g t)
  have h₂ := (hdd.tendsto_slope.comp lim').const_mul ((t : ℂ) * f t)
  have same : g t * f 0 = t * f t * -(v : ℂ) :=
    tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun n => iter n t)) h₂
  rw [h0, mul_one] at same
  exact same.trans (by ring)

/-- Solve the resulting linear differential equation. -/
private theorem gaussianSolution {f : ℝ → ℂ} {v : ℝ}
    (h0 : f 0 = 1)
    (hd : ∀ t : ℝ, HasDerivAt f (-(v : ℂ) * t * f t) t) (t : ℝ) :
    f t = cexp (-(v : ℂ) * t^2 / 2) := by
  let H (x : ℝ) := f x * cexp ((v : ℂ) * x^2 / 2)
  have h (x : ℝ) : HasDerivAt H 0 x := by
    have d := (((hasDerivAt_id' x).ofReal_comp.pow 2).const_mul (v : ℂ)).div_const 2
    convert (hd x).mul d.cexp using 1
    simp
    ring
  have eq := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) t 0
  simp [H, h0] at eq
  rw [neg_mul, neg_div, Complex.exp_neg, ← one_mul (cexp _ )⁻¹, ← eq,
    mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]

section Moments
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (L : StrongDual ℝ E)

private def phase (t : ℝ) (x : E) : ℂ := cexp ((↑(t * L x) : ℂ) * I)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem phaseNorm (t : ℝ) (x : E) : ‖phase L t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

omit [MeasurableSpace E] [BorelSpace E] in
private theorem phaseDeriv (t : ℝ) (x : E) :
    HasDerivAt (fun s => phase L s x) (phase L t x * (L x * I)) t := by
  simpa only [one_mul] using
    (((hasDerivAt_id' t).mul_const (L x)).ofReal_comp.mul_const I).cexp

private def φ (t : ℝ) : ℂ := ∫ x, phase L t x ∂μ

private def ψ (t : ℝ) : ℂ := ∫ x, phase L t x * (L x * I) ∂μ

omit [BorelSpace E] in
private theorem φzero : φ μ L 0 = 1 := by simp [φ, phase]

private theorem φderiv (hm : MemLp L 2 μ) (t : ℝ) : HasDerivAt (φ μ L) (ψ μ L t) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := phase L) (F' := fun t x => phase L t x * (L x * I))
    (bound := fun x => ‖L x‖) (s := Set.univ) Filter.univ_mem ?_ ?_ ?_ ?_
    (hm.integrable (by norm_num)).norm ?_).2
  · exact Eventually.of_forall fun _ => by unfold phase; fun_prop
  · exact (integrable_const (1 : ℝ)).mono (by unfold phase; fun_prop)
      (Eventually.of_forall fun _ => by rw [phaseNorm, norm_one])
  · unfold phase
    fun_prop
  · exact Eventually.of_forall fun x t _ => by
      simp only [norm_mul, phaseNorm, norm_real, Complex.norm_I, mul_one, one_mul, le_refl]
  · exact Eventually.of_forall fun x t _ => phaseDeriv L t x

private theorem ψderiv (hm : MemLp L 2 μ) :
    HasDerivAt (ψ μ L) (-↑(∫ x, L x ^ 2 ∂μ)) 0 := by
  have h : HasDerivAt (ψ μ L) (∫ x, phase L 0 x * (L x * I) * (L x * I) ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x => phase L t x * (L x * I))
      (F' := fun t x => phase L t x * (L x * I) * (L x * I))
      (s := Set.univ) Filter.univ_mem ?_ ?_ ?_ ?_ hm.integrable_sq ?_).2
    · exact Eventually.of_forall fun _ => by unfold phase; fun_prop
    · refine (hm.integrable (by norm_num)).norm.mono (by unfold phase; fun_prop)
        (Eventually.of_forall fun _ => ?_)
      simp only [norm_mul, phaseNorm, norm_real, Complex.norm_I, one_mul, mul_one,
        norm_norm, le_refl]
    · unfold phase
      fun_prop
    · exact Eventually.of_forall fun x t _ => by
        simp only [norm_mul, phaseNorm, norm_real, Complex.norm_I, one_mul, mul_one,
          ← sq, Real.norm_eq_abs, sq_abs, le_refl]
    · exact Eventually.of_forall fun x t _ => (phaseDeriv L t x).mul_const _
  convert h using 1
  rw [← integral_complex_ofReal, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp [phase, ← sq, mul_pow, Complex.I_sq]

omit [BorelSpace E] [IsProbabilityMeasure μ] in
private theorem φeq (t : ℝ) : φ μ L t = charFunDual μ (t • L) := by
  simp only [φ, phase, charFunDual_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    smul_eq_mul]

/-- A single identity of probability measures. Convolution uses the product
measure, hence the two copies are independent in the full joint law. -/
def Replicates (μ : Measure E) : Prop :=
  μ = (μ ∗ μ).map (fun x : E => (Real.sqrt 2)⁻¹ • x)

variable [SecondCountableTopology E]

private theorem φrep (h : Replicates μ) (t : ℝ) :
    φ μ L t = φ μ L ((Real.sqrt 2)⁻¹ * t) ^ 2 := by
  let T : E →L[ℝ] E := (Real.sqrt 2)⁻¹ • ContinuousLinearMap.id ℝ E
  have eq : (t • L).comp T = ((Real.sqrt 2)⁻¹ * t) • L := by
    ext x
    simp [T, mul_left_comm, mul_assoc]
  calc
    _ = charFunDual ((μ ∗ μ).map T) (t • L) := by
      rw [φeq]; exact congrArg (fun ν => charFunDual ν (t • L)) h
    _ = _ := by rw [charFunDual_map, eq, charFunDual_conv, φeq, sq]

/-- The exact centered Gaussian law of each projection, including the zero-variance case. -/
theorem projection (h : Replicates μ) (hm : MemLp L 2 μ) :
    μ.map L = gaussianReal 0 (∫ x, L x ^ 2 ∂μ).toNNReal := by
  have pos : 0 < (Real.sqrt 2)⁻¹ := by positivity
  have lt : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀
    (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have hs : 2 * (Real.sqrt 2)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have d (t : ℝ) : HasDerivAt (φ μ L) (-↑(∫ x, L x ^ 2 ∂μ) * t * φ μ L t) t := by
    rw [← ode pos lt hs (φzero μ L) (φderiv μ L hm) (ψderiv μ L hm) (φrep μ L h)]
    exact φderiv μ L hm t
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_eq_charFunDual_smul, ← φeq, gaussianSolution (φzero μ L) d,
    charFun_gaussianReal, Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]
  simp only [ofReal_zero, mul_zero, zero_mul, zero_sub, neg_mul, neg_div]

/-- In particular this applies to a pair law on ℝ × ℝ, including singular laws. -/
theorem isGaussian (h : Replicates μ) (hm : MemLp id 2 μ) : IsGaussian μ := by
  apply isGaussian_of_map_eq_gaussianReal
  exact fun L => ⟨_, _, projection μ L h (hm.continuousLinearMap_comp L)⟩

end Moments

section Pairs
open Set

/-- Upper rectangles determine the entire law, including mass on boundary lines. -/
theorem ext_tails {μ ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ a b : ℝ, μ (Ici a ×ˢ Ici b) = ν (Ici a ×ˢ Ici b)) : μ = ν := by
  have span : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := by
    refine ⟨fun n : ℕ => Ici (-(n : ℝ)), fun n => ⟨_, rfl⟩, ?_⟩
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, h⟩ := exists_nat_gt (-x)
    exact mem_iUnion.mpr ⟨n, by change -(n : ℝ) ≤ x; linarith⟩
  have gen : MeasurableSpace.generateFrom (range (Ici : ℝ → Set ℝ)) =
      (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Ici (α := ℝ)).symm.trans BorelSpace.measurable_eq.symm
  refine ext_of_generate_finite _ (generateFrom_eq_prod gen gen span span).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (by simp)
  rintro _ ⟨_, ⟨a,rfl⟩, _, ⟨b,rfl⟩, rfl⟩
  exact h a b

/-- One replication test per pair of thresholds. Both sums use the same two
independent copies, so all within-copy dependence is retained. -/
def TailReplication (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ a b : ℝ, μ (Ici a ×ˢ Ici b) = (μ.prod μ) {z |
    a ≤ (Real.sqrt 2)⁻¹ * (z.1.1 + z.2.1) ∧
    b ≤ (Real.sqrt 2)⁻¹ * (z.1.2 + z.2.2)}

theorem TailReplication.replicates {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (h : TailReplication μ) : Replicates μ := by
  unfold Replicates Measure.conv
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have : IsProbabilityMeasure ((μ.prod μ).map (fun z => (Real.sqrt 2)⁻¹ • (z.1 + z.2))) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  refine @ext_tails _ _ _ this ?_
  intro a b
  rw [Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  exact h a b

/-- Finite marginal second moments and exact replication of upper rectangles
suffice. This includes coincident, opposite and constant readings. -/
theorem gaussianPair {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (h : TailReplication μ) (hx : MemLp Prod.fst 2 μ) (hy : MemLp Prod.snd 2 μ) :
    IsGaussian μ :=
  isGaussian μ h.replicates (memLp_prod_iff.mpr ⟨hx, hy⟩)

end Pairs
end Graviterra.Replication

#print axioms Graviterra.Replication.projection
#print axioms Graviterra.Replication.isGaussian
#print axioms Graviterra.Replication.ext_tails
#print axioms Graviterra.Replication.TailReplication.replicates
#print axioms Graviterra.Replication.gaussianPair
