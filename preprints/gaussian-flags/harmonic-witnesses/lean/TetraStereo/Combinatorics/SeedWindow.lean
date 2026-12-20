import TetraStereo.Combinatorics.SeedConvolution

/-! An independent row of harmonic readings only needs a density bound
in the limit. The finite-stage distributions may have atoms. -/
namespace Graviterra.Seed
open Harmonic Set MeasureTheory ProbabilityTheory SignedSelection Filter
open scoped Topology
noncomputable section

theorem normalWindow (a b : ℝ) (hab : a ≤ b) :
    std.real (Ici a) - std.real (Ici b) ≤ b-a := by
  unfold std
  rw [← measureReal_diff (Ici_subset_Ici.mpr hab) measurableSet_Ici,
    show Ici a \ Ici b = Ico a b by ext x; simp,measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have bound (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one,mul_one,sub_zero]
    have r : 1 ≤ Real.sqrt (2 * Real.pi) := by
      nlinarith [Real.two_le_pi,Real.sqrt_nonneg (2 * Real.pi),
        Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
    apply mul_le_one₀ (inv_le_one_of_one_le₀ r) (Real.exp_pos _).le
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have h := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_const (C := (1:ℝ)) (measure_Ico_lt_top (μ := volume) (a := a) (b := b)).ne)
    measurableSet_Ico (fun x _ => bound x)
  simpa [setIntegral_const,Real.volume_real_Ico_of_le hab] using h

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q m : ℕ}

def rowLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ℕ) : Measure ℝ :=
  row μ (weight i)

instance (i : ℕ) : IsProbabilityMeasure (rowLaw μ i) := by
  unfold rowLaw
  infer_instance

def ensemble (μ : Measure ℝ) [IsProbabilityMeasure μ] (i q : ℕ) : Measure (Fin q → ℝ) :=
  Measure.pi (fun _ => rowLaw μ i)

instance (i q : ℕ) : IsProbabilityMeasure (ensemble μ i q) := by
  unfold ensemble
  infer_instance

def upper (q : ℕ) (a : ℝ) : Set (Fin q → ℝ) := score (equal q) ⁻¹' Ici a

theorem rowSecond (h : Moments μ 1) (i : ℕ) :
    Integrable (fun x => x^2) (rowLaw μ i) ∧
    (∫ x, x^2 ∂rowLaw μ i) = 1 := by
  obtain ⟨ok,eq⟩ := scoreMoment h (weight i)
  change Integrable (fun x : ℝ => x^2) ((Measure.pi (fun _ => μ)).map (score (weight i))) ∧
    (∫ x : ℝ, x^2 ∂(Measure.pi (fun _ => μ)).map (score (weight i))) = 1
  rw [integrable_map_measure (by fun_prop) (scoreMeas _).aemeasurable,
    integral_map (scoreMeas _).aemeasurable (by fun_prop)]
  exact ⟨ok,eq.trans (normalized i)⟩

theorem large (h : Moments μ 1) (hm : 0 < m) (q i : ℕ) :
    (ensemble μ i q).real {x | ∃ j, (m:ℝ)^2 ≤ (x j)^2} ≤ (q:ℝ)/(m:ℝ)^2 := by
  let B (j : Fin q) := {x : Fin q → ℝ | (m:ℝ)^2 ≤ (x j)^2}
  have le (j : Fin q) : (ensemble μ i q).real (B j) ≤ 1/(m:ℝ)^2 := by
    have pr : MeasurePreserving (fun x : Fin q → ℝ => x j) (ensemble μ i q) (rowLaw μ i) :=
      measurePreserving_eval _ j
    change (ensemble μ i q).real ((fun x => x j) ⁻¹' {t : ℝ | (m:ℝ)^2 ≤ t^2}) ≤ _
    rw [← map_measureReal_apply (measurable_pi_apply j) (by measurability), pr.map_eq]
    have u := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall (fun x => sq_nonneg x)) (rowSecond h i).1 ((m:ℝ)^2)
    rw [(rowSecond h i).2] at u
    exact (le_div_iff₀' (by positivity : 0 < (m:ℝ)^2)).mpr u
  rw [show {x : Fin q → ℝ | ∃ j, (m:ℝ)^2 ≤ (x j)^2} = ⋃ j, B j by ext; simp [B]]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun j _ => le j)).trans ?_)
  simp [div_eq_mul_inv]

theorem upperTail (i q : ℕ) (a : ℝ) :
    (ensemble μ i q).real (upper q a) =
      (row (row μ (weight i) : Measure ℝ) (equal q) : Measure ℝ).real (Ici a) := by
  change _ = ((ensemble μ i q).map (score (equal q))).real (Ici a)
  exact (map_measureReal_apply (scoreMeas _) measurableSet_Ici).symm

theorem upperLimit (h : Moments μ 1) (hq : 0 < q) (a : ℝ) :
    Tendsto (fun i => (ensemble μ i q).real (upper q a)) atTop (𝓝 (std.real (Ici a))) := by
  simp_rw [upperTail]
  exact blockTail h one_ne_zero hq a

/-- A lower bound for ranks of finite grids follows once all inputs
inside the truncation box above the raised threshold are covered. -/
theorem miss (h : Moments μ 1) (hq : 0 < q) (hm : 0 < m) (a : ℝ)
    (r : ℕ → ℝ)
    (covers : ∀ i, (ensemble μ i q).real
      {x | x ∈ upper q (a + q/(m:ℝ)) ∧ ∀ j, (x j)^2 < (m:ℝ)^2} ≤ r i) :
    upTo (fun i => (m:ℝ)^2 * ((ensemble μ i q).real (upper q a) - r i))
      ((q:ℝ)*(1 + (m:ℝ))) := by
  let b := a + q/(m:ℝ)
  have bv := normalWindow a b (by unfold b; exact le_add_of_nonneg_right (by positivity))
  have lim := ((upperLimit h hq a).sub (upperLimit h hq b)).const_mul ((m:ℝ)^2)
  intro ε he
  have pos : 0 < (m:ℝ) := by positivity
  have eq : (m:ℝ)^2 * (b - a) = q * (m:ℝ) := by unfold b; field_simp; ring
  filter_upwards [lim.eventually (gt_mem_nhds
    (show (m:ℝ)^2 * (std.real (Ici a) - std.real (Ici b)) < q*(m:ℝ) + ε from
      lt_of_le_of_lt ((mul_le_mul_of_nonneg_left bv (sq_nonneg _)).trans_eq eq)
        (lt_add_of_pos_right _ he)))] with i hi
  have sub : upper q b ⊆
      {x | x ∈ upper q b ∧ ∀ j, (x j)^2 < (m:ℝ)^2} ∪
      {x | ∃ j, (m:ℝ)^2 ≤ (x j)^2} := by
    intro x hx
    by_cases ok : ∀ j, (x j)^2 < (m:ℝ)^2
    · exact Or.inl ⟨hx,ok⟩
    push Not at ok
    exact Or.inr ok
  have le := (measureReal_mono (μ := ensemble μ i q) sub).trans
    ((measureReal_union_le _ _).trans (add_le_add (covers i) (large h hm q i)))
  have k := mul_le_mul_of_nonneg_left le (sq_nonneg (m:ℝ))
  rw [mul_add,mul_div_cancel₀ _ (by positivity : (m:ℝ)^2 ≠ 0)] at k
  linarith

#print axioms normalWindow
#print axioms rowSecond
#print axioms large
#print axioms miss
end
end Graviterra.Seed
