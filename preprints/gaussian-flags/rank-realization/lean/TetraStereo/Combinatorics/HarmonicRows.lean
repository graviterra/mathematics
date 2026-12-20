import TetraStereo.Combinatorics.HarmonicWeak
import TetraStereo.Combinatorics.HarmonicCopy
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Harmonic rows and independent blocks

Row n has n+1 columns to avoid an empty normalized row. Each column k uses
the weight 1 / sqrt ((k+1) H_{n+1}). The weak limit is a Gaussian, also
when every row is grouped into any fixed number of independent blocks.
-/
noncomputable section
namespace Graviterra.Harmonic
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal

/-- The very same coefficients as in the copy-defect theorem. -/
def weight (n : ℕ) (i : Fin (n+1)) : ℝ := HarmonicCopy.weight (n+1) i.val

theorem normalized (n : ℕ) : ∑ i, (weight n i)^2 = 1 := by
  rw [show (∑ i, (weight n i)^2) = ∑ j ∈ Finset.range (n+1), HarmonicCopy.weight (n+1) j ^ 2
    from Fin.sum_univ_eq_sum_range (fun j => HarmonicCopy.weight (n+1) j ^ 2) (n+1)]
  exact HarmonicCopy.weight_unit (Nat.succ_pos n)

theorem vanishing (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i, |weight n i| < δ := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (HarmonicCopy.uniform_small hd)]
    with n hn
  intro i
  rw [weight, abs_of_nonneg (HarmonicCopy.weight_nonneg _ _)]
  exact hn i.val

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ≥0}

theorem harmonicCLT (h : Moments μ v) :
    Tendsto (fun n => row μ (weight n)) atTop (𝓝 (normal v)) :=
  centralLimit h weight normalized vanishing

theorem tails {ν : ℕ → ProbabilityMeasure ℝ} (lim : Tendsto ν atTop (𝓝 (normal v)))
    (hv : v ≠ 0) (a : ℝ) :
    Tendsto (fun n => (ν n : Measure ℝ).real (Ici a)) atTop
      (𝓝 ((gaussianReal 0 v).real (Ici a))) := by
  haveI : NoAtoms (gaussianReal 0 v) := noAtoms_gaussianReal hv
  have bd : (normal v : Measure ℝ) (frontier (Ici a)) = 0 := by
    change gaussianReal 0 v (frontier (Ici a)) = 0
    rw [frontier_Ici, measure_singleton]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' lim bd)

section Blocks
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Flatten independent blocks without changing the law. -/
theorem flatten (a : ι → ℝ) (w : κ → ℝ) :
    row (row μ w : Measure ℝ) a = row μ (fun z : ι × κ => a z.1 * w z.2) := by
  apply Subtype.ext
  change (row (row μ w : Measure ℝ) a : Measure ℝ) = (row μ _ : Measure ℝ)
  apply Measure.ext_of_charFun
  ext t
  simp_rw [rowChar, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  congr 1
  ring

theorem blocksCLT (h : Moments μ v) {a : ι → ℝ} (unit : ∑ i, (a i)^2 = 1) :
    Tendsto (fun n => row (row μ (weight n) : Measure ℝ) a) atTop (𝓝 (normal v)) := by
  simp_rw [flatten]
  refine centralLimit h (fun n (z : ι × Fin (n+1)) => a z.1 * weight n z.2) ?_ ?_
  · intro n
    simp_rw [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, normalized, mul_one]
    exact unit
  · intro δ hd
    filter_upwards [vanishing δ hd] with n hn
    intro z
    have l : (a z.1)^2 ≤ 1 := (Finset.single_le_sum (f := fun j => (a j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ z.1)).trans unit.le
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _)
      (show |a z.1| ≤ 1 by nlinarith [sq_abs (a z.1)])) (hn z.2)

end Blocks

theorem median (hv : v ≠ 0) : (gaussianReal 0 v).real (Ici 0) = 1/2 := by
  haveI : NoAtoms (gaussianReal 0 v) := noAtoms_gaussianReal hv
  have e : (gaussianReal 0 v).real (Ici 0) = (gaussianReal 0 v).real (Iic 0) := by
    have u := map_measureReal_apply (μ := gaussianReal 0 v)
      (f := fun x : ℝ => -x) (by fun_prop) (measurableSet_Ici (a := (0:ℝ)))
    rw [gaussianReal_map_neg, neg_zero] at u
    exact u.trans (congrArg _ (by ext x; simp))
  have m := measureReal_union_add_inter (μ := gaussianReal 0 v) (s := Ici (0:ℝ))
    (measurableSet_Iic (a := (0:ℝ)))
  rw [show Ici (0:ℝ) ∪ Iic 0 = univ by ext x; simp [le_total],
      show Ici (0:ℝ) ∩ Iic 0 = {0} by ext x; simp [le_antisymm_iff, and_comm],
      probReal_univ, measureReal_def, measure_singleton, ENNReal.toReal_zero] at m
  linarith

/-- Uniform q-way normalization, including the three-bit median test. -/
def equal (q : ℕ) (_ : Fin q) : ℝ := (Real.sqrt (q:ℝ))⁻¹

theorem equal_unit {q : ℕ} (hq : 0 < q) : ∑ i, (equal q i)^2 = 1 := by
  have p : 0 < (q:ℝ) := by exact_mod_cast hq
  simp [equal, inv_pow, Real.sq_sqrt p.le, mul_inv_cancel₀ p.ne']

theorem blockTail (h : Moments μ v) (hv : v ≠ 0) {q : ℕ} (hq : 0 < q) (a : ℝ) :
    Tendsto (fun n => (row (row μ (weight n) : Measure ℝ) (equal q) : Measure ℝ).real (Ici a))
      atTop (𝓝 ((gaussianReal 0 v).real (Ici a))) :=
  tails (blocksCLT h (equal_unit hq)) hv a

theorem medianThree (h : Moments μ v) (hv : v ≠ 0) :
    Tendsto (fun n => (row (row μ (weight n) : Measure ℝ) (equal 3) : Measure ℝ).real (Ici 0))
      atTop (𝓝 (1/2)) := by
  rw [← median hv]
  exact blockTail h hv (by norm_num : 0 < (3:ℕ)) 0

/-- Joint convergence on all upper rectangles in an independent chart.
The indices may be arbitrary finite sets. -/
theorem rectangles (h : Moments μ v) (hv : v ≠ 0) {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Tendsto (fun n => (Measure.pi (fun _ : ι => (row μ (weight n) : Measure ℝ))).real
      (Set.pi univ (fun i => Ici (a i)))) atTop
        (𝓝 ((Measure.pi (fun _ : ι => gaussianReal 0 v)).real
          (Set.pi univ (fun i => Ici (a i))))) := by
  simp only [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  exact tendsto_finset_prod _ (fun i _ => tails (harmonicCLT h) hv (a i))

/-- A fixed small interval around a given threshold has arbitrarily small
limiting mass. The starting distribution can have atoms. -/
theorem smallWindow (h : Moments μ v) (hv : v ≠ 0) (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (row μ (weight n) : Measure ℝ).real (Icc (a-δ) (a+δ)) < ε := by
  haveI : NoAtoms (gaussianReal 0 v) := noAtoms_gaussianReal hv
  have lim : Tendsto (fun δ : ℝ => (gaussianReal 0 v).real (Icc (a-δ) (a+δ)))
      (𝓝 0) (𝓝 0) := by
    simpa only [ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0:ENNReal) ≠ ⊤)).comp
        (tendsto_measure_Icc (gaussianReal 0 v) a)
  have self : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hε⟩ := (self.and
    ((lim.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually (gt_mem_nhds he))).exists
  have pos : 0 < δ := hδ
  have bd : (normal v : Measure ℝ) (frontier (Icc (a-δ) (a+δ))) = 0 := by
    change gaussianReal 0 v _ = 0
    rw [frontier_Icc (by linarith : a-δ ≤ a+δ)]
    exact ((Set.finite_singleton _).insert _).measure_zero _
  have lt := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (harmonicCLT h) bd
  exact ⟨δ, pos, ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lt).eventually
    (gt_mem_nhds hε)⟩

private lemma splitWindow (a δ : ℝ) (pos : 0 < δ) : {z : ℝ × ℝ | ¬ (a ≤ z.1 ↔ a ≤ z.2)} ⊆
      (Prod.fst ⁻¹' Icc (a-δ) (a+δ)) ∪ {z | δ^2 ≤ (z.1-z.2)^2} := by
    intro z hz
    by_cases hx : z.1 ∈ Icc (a-δ) (a+δ)
    · exact Or.inl hx
    right
    change δ^2 ≤ (z.1-z.2)^2
    apply sq_le_sq.mpr
    rw [abs_of_pos pos]
    by_contra! bad
    obtain ⟨l,r⟩ := abs_lt.mp bad
    change ¬ (a ≤ z.1 ↔ a ≤ z.2) at hz
    apply hz
    constructor
    · intro h₁
      by_contra! h₂
      exact hx ⟨by linarith, by linarith⟩
    · intro h₂
      by_contra! h₁
      exact hx ⟨by linarith, by linarith⟩

private lemma splitBound (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]
    (a δ : ℝ) (pos : 0 < δ) (int : Integrable (fun z => (z.1 - z.2)^2) P) :
    P.real {z | ¬ (a ≤ z.1 ↔ a ≤ z.2)} ≤ (P.map Prod.fst).real (Icc (a-δ) (a+δ)) +
      (∫ z, (z.1 - z.2)^2 ∂P) / δ^2 := by
  have markov := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun z => (z.1-z.2)^2)
    (Eventually.of_forall (fun z => sq_nonneg (z.1-z.2))) int (δ^2)
  rw [map_measureReal_apply measurable_fst measurableSet_Icc]
  refine le_trans (measureReal_mono (μ := P) (splitWindow a δ pos)) ?_
  refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
  exact (le_div_iff₀' (by positivity : 0 < δ^2)).mpr markov

/-- A coupling with the copy defect as a squared-distance bound makes every
fixed threshold agree in the limit. No joint Gaussian assumption is used. -/
theorem threshold (h : Moments μ v) (hv : v ≠ 0) (a : ℝ) {q : ℕ} (hq : 0 < q)
    (P : ℕ → Measure (ℝ × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (left : ∀ n, (P n).map Prod.fst = (row μ (weight n) : Measure ℝ))
    (int : ∀ n, Integrable (fun z => (z.1 - z.2)^2) (P n))
    (cost : ∀ n, (∫ z, (z.1 - z.2)^2 ∂P n) ≤ HarmonicCopy.defect (n+1) q) :
    Tendsto (fun n => (P n).real {z | ¬ (a ≤ z.1 ↔ a ≤ z.2)}) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, pos, window⟩ := smallWindow h hv a (half_pos he)
  have limit : Tendsto (fun n => HarmonicCopy.defect (n+1) q / δ^2) atTop (𝓝 0) := by
    simpa only [zero_div] using
      ((HarmonicCopy.defect_tends_zero hq).comp (tendsto_add_atTop_nat 1)).div_const (δ^2)
  filter_upwards [window, limit.eventually (gt_mem_nhds (half_pos he))] with n win tail
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  apply lt_of_le_of_lt (splitBound (P n) a δ pos (int n))
  rw [left]
  exact (add_lt_add win (lt_of_le_of_lt (div_le_div_of_nonneg_right (cost n)
    (sq_nonneg δ)) tail)).trans_eq (add_halves ε)

end Graviterra.Harmonic
#print axioms Graviterra.Harmonic.harmonicCLT
#print axioms Graviterra.Harmonic.flatten
#print axioms Graviterra.Harmonic.blocksCLT
#print axioms Graviterra.Harmonic.blockTail
#print axioms Graviterra.Harmonic.medianThree
#print axioms Graviterra.Harmonic.rectangles
#print axioms Graviterra.Harmonic.smallWindow
#print axioms Graviterra.Harmonic.threshold
