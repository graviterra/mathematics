import TetraStereo.Combinatorics.HarmonicRows
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Basic

/-!
# Coupling harmonic sums with their normalized independent copies

The two readings are linear forms in exactly the same product-space sample.
Coordinates are independent. The two readings need not be independent.
-/
noncomputable section
namespace Graviterra.Harmonic
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

section Joint
variable {ι : Type} [Fintype ι]

def score (w x : ι → ℝ) := ∑ i, w i * x i

lemma scoreMeas (w : ι → ℝ) : Measurable (score w) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

/-- Independent centered, unit-variance coordinates realize the coefficient
space isometrically in L², even for purely atomic marginals. -/
theorem scoreMoment (h : Moments μ 1) (w : ι → ℝ) :
    let P := Measure.pi (fun _ : ι => μ)
    Integrable (fun x => (score w x)^2) P ∧
      (∫ x, (score w x)^2 ∂P) = ∑ i, (w i)^2 := by
  let P := Measure.pi (fun _ : ι => μ)
  let X (i : ι) (x : ι → ℝ) := w i * x i
  have proj (i : ι) : MeasurePreserving (fun x : ι → ℝ => x i) P μ :=
    measurePreserving_eval (fun _ : ι => μ) i
  have sq (i : ι) : MemLp (X i) 2 P :=
    (h.square.comp_measurePreserving (proj i)).const_mul (w i)
  have m : MemLp (score w) 2 P :=
    memLp_finset_sum (f := X) Finset.univ (fun i _ => sq i)
  refine ⟨m.integrable_sq, ?_⟩
  have mean (i : ι) : (∫ x : ι → ℝ, x i ∂P) = 0 := by
    have e := integral_map (proj i).aemeasurable (f := id) (by fun_prop)
    rw [(proj i).map_eq] at e
    exact e.symm.trans h.mean
  have center : (∫ x, score w x ∂P) = 0 := by
    unfold score
    rw [integral_finset_sum _ (fun i _ => (sq i).integrable (by norm_num))]
    exact Finset.sum_eq_zero fun i _ => by
      change (∫ x : ι → ℝ, w i * x i ∂P) = 0
      rw [integral_const_mul, mean, mul_zero]
  have indep : iIndepFun X P := iIndepFun_pi (μ := fun _ : ι => μ)
    (X := fun i x => w i * x) (fun _ => by fun_prop)
  have v : variance id μ = 1 := by
    rw [variance_of_integral_eq_zero measurable_id.aemeasurable h.mean]
    simpa using h.second
  have vi (i : ι) : variance (X i) P = (w i)^2 := by
    have e : variance (fun x : ι → ℝ => x i) P = variance id μ :=
      (proj i).variance_fun_comp measurable_id.aemeasurable
    change variance (fun x : ι → ℝ => w i * x i) P = _
    rw [variance_const_mul _ (fun x : ι → ℝ => x i), e, v, mul_one]
  have equal : score w = ∑ i, X i := by
    funext x
    simp [score, X]
  rw [← variance_of_integral_eq_zero m.aemeasurable center, equal,
    IndepFun.variance_sum (fun i _ => sq i) (fun _ _ _ _ ne => indep.indepFun ne)]
  exact Finset.sum_congr rfl fun i _ => vi i

def joint (μ : Measure ℝ) (u v : ι → ℝ) : Measure (ℝ × ℝ) :=
  (Measure.pi (fun _ : ι => μ)).map (fun x => (score u x, score v x))

instance (u v : ι → ℝ) : IsProbabilityMeasure (joint μ u v) :=
  Measure.isProbabilityMeasure_map ((scoreMeas u).prodMk (scoreMeas v)).aemeasurable

theorem leftLaw (u v : ι → ℝ) : (joint μ u v).map Prod.fst = (row μ u : Measure ℝ) := by
  rw [joint, Measure.map_map measurable_fst ((scoreMeas u).prodMk (scoreMeas v))]
  rfl

theorem rightLaw (u v : ι → ℝ) : (joint μ u v).map Prod.snd = (row μ v : Measure ℝ) := by
  rw [joint, Measure.map_map measurable_snd ((scoreMeas u).prodMk (scoreMeas v))]
  rfl

theorem jointCost (h : Moments μ 1) (u v : ι → ℝ) :
    Integrable (fun z => (z.1-z.2)^2) (joint μ u v) ∧
      (∫ z, (z.1-z.2)^2 ∂joint μ u v) = ∑ i, (u i - v i)^2 := by
  let P := Measure.pi (fun _ : ι => μ)
  let F (x : ι → ℝ) := (score u x, score v x)
  let d (z : ℝ × ℝ) := (z.1-z.2)^2
  have hf : Measurable F := (scoreMeas u).prodMk (scoreMeas v)
  have hd : Measurable d := by unfold d; fun_prop
  have eq : d ∘ F = fun x => (score (fun i => u i - v i) x)^2 := by
    funext x
    simp only [d, F, score, Function.comp_apply, sub_mul, Finset.sum_sub_distrib]
  change Integrable d (P.map F) ∧ (∫ z, d z ∂P.map F) = _
  rw [integrable_map_measure hd.aestronglyMeasurable hf.aemeasurable, eq,
    integral_map hf.aemeasurable hd.aestronglyMeasurable, ← Function.comp_def, eq]
  exact scoreMoment h (fun i => u i - v i)

end Joint

/-- The first form uses only the first m slots. The second uses the fixed
permutation of all q*m slots from the coefficient comparison. -/
def coupling (μ : Measure ℝ) (m q : ℕ) : Measure (ℝ × ℝ) :=
  joint μ (fun i : Fin (q*m) => HarmonicCopy.padded m i)
    (fun i => HarmonicCopy.copy m q i)

instance (m q : ℕ) : IsProbabilityMeasure (coupling μ m q) := by
  unfold coupling
  infer_instance

theorem sourceLaw (n : ℕ) {q : ℕ} (hq : 0 < q) :
    (coupling μ (n+1) q).map Prod.fst = (row μ (weight n) : Measure ℝ) := by
  rw [coupling, leftLaw]
  apply Measure.ext_of_charFun
  ext t
  rw [rowChar, rowChar]
  let f (i : ℕ) := charFun μ (HarmonicCopy.padded (n+1) i * t)
  let g (i : ℕ) := charFun μ (HarmonicCopy.weight (n+1) i * t)
  change (∏ i : Fin (q*(n+1)), f i.val) = ∏ i : Fin (n+1), g i.val
  rw [Fin.prod_univ_eq_prod_range f (q*(n+1)), Fin.prod_univ_eq_prod_range g (n+1)]
  calc
    _ = ∏ i ∈ Finset.range (n+1), f i := by
      symm
      refine Finset.prod_subset (Finset.range_mono (Nat.le_mul_of_pos_left _ hq)) ?_
      intro i _ hi
      have hi' : ¬ i ≤ n := by simpa using hi
      simp [f, HarmonicCopy.padded, hi']
    _ = _ := Finset.prod_congr rfl fun i hi => by
      simp [f, g, HarmonicCopy.padded_head (Finset.mem_range.mp hi)]

theorem replicaLaw (n q : ℕ) :
    (coupling μ (n+1) q).map Prod.snd =
      (row (row μ (weight n) : Measure ℝ) (equal q) : Measure ℝ) := by
  rw [coupling, rightLaw, flatten]
  apply Measure.ext_of_charFun
  ext t
  rw [rowChar, rowChar]
  let e : (Fin q × Fin (n+1)) ≃ Fin (q*(n+1)) :=
    finProdFinEquiv.trans (HarmonicCopy.slot (n+1) q)
  rw [← e.prod_comp (fun i => charFun μ (HarmonicCopy.copy (n+1) q i * t))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases i with ⟨j,k⟩
  simp only [e, Equiv.trans_apply, HarmonicCopy.copy_arranged, weight, equal,
    div_eq_mul_inv, mul_comm (Real.sqrt (q:ℝ))⁻¹]

/-- Exact finite cost on the common sample, with no Gaussian hypothesis. -/
theorem cost (h : Moments μ 1) (m q : ℕ) :
    Integrable (fun z => (z.1-z.2)^2) (coupling μ m q) ∧
      (∫ z, (z.1-z.2)^2 ∂coupling μ m q) = HarmonicCopy.defect m q := by
  unfold coupling HarmonicCopy.defect
  rw [← Fin.sum_univ_eq_sum_range]
  exact jointCost h _ _

/-- Every fixed threshold agrees with probability tending to one. Both
marginals have the desired laws at every finite stage. -/
theorem copyThreshold (h : Moments μ 1) (a : ℝ) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun n => (coupling μ (n+1) q).real {z | ¬ (a ≤ z.1 ↔ a ≤ z.2)})
      atTop (𝓝 0) :=
  threshold h one_ne_zero a hq (fun n => coupling μ (n+1) q)
    (fun n => sourceLaw n hq) (fun n => (cost h (n+1) q).1) (fun n => (cost h (n+1) q).2.le)

/-- All entries of a fixed finite threshold list can be compared on the
very same sample, with simultaneous failure probability tending to zero. -/
theorem copyThresholds (h : Moments μ 1) {ι : Type*} [Fintype ι]
    (a : ι → ℝ) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun n => (coupling μ (n+1) q).real
      {z | ∃ i, ¬ (a i ≤ z.1 ↔ a i ≤ z.2)}) atTop (𝓝 0) := by
  let S (i : ι) := {z : ℝ × ℝ | ¬ (a i ≤ z.1 ↔ a i ≤ z.2)}
  have upper : Tendsto (fun n => ∑ i, (coupling μ (n+1) q).real (S i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finset_sum Finset.univ fun i _ => copyThreshold h (a i) hq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => measureReal_nonneg) fun n => ?_
  rw [show {z : ℝ × ℝ | ∃ i, ¬ (a i ≤ z.1 ↔ a i ≤ z.2)} = ⋃ i, S i by ext z; simp [S]]
  exact measureReal_iUnion_fintype_le _

private theorem disagreement (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] (a : ℝ) :
    P.real {z | ¬ (a ≤ z.1 ↔ a ≤ z.2)} =
      P.real {z | a ≤ z.1} + P.real {z | a ≤ z.2} - 2 * P.real {z | a ≤ z.1 ∧ a ≤ z.2} := by
  let A := {z : ℝ × ℝ | a ≤ z.1}
  let B := {z : ℝ × ℝ | a ≤ z.2}
  have ma : MeasurableSet A := measurableSet_le measurable_const measurable_fst
  have mb : MeasurableSet B := measurableSet_le measurable_const measurable_snd
  have e := measureReal_union_add_inter (μ := P) (s := A) mb
  have d := measureReal_inter_add_diff (μ := P) (s := A ∪ B) (ma.inter mb)
  rw [Set.inter_eq_self_of_subset_right
    (Set.inter_subset_left.trans Set.subset_union_left : A ∩ B ⊆ A ∪ B)] at d
  rw [show {z : ℝ × ℝ | ¬ (a ≤ z.1 ↔ a ≤ z.2)} = (A ∪ B) \ (A ∩ B) by
        ext z; simp only [A, B, Set.mem_setOf_eq, Set.mem_diff, Set.mem_union, Set.mem_inter_iff]
        tauto]
  change _ = P.real A + P.real B - 2 * P.real (A ∩ B)
  linarith

/-- The same limit written entirely in terms of the two marginal tails and
the joint tail, for comparison with the lattice rank distance. -/
theorem copyDistance (h : Moments μ 1) (a : ℝ) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun n =>
      (row μ (weight n) : Measure ℝ).real (Set.Ici a) +
      (row (row μ (weight n) : Measure ℝ) (equal q) : Measure ℝ).real (Set.Ici a) -
      2 * (coupling μ (n+1) q).real {z | a ≤ z.1 ∧ a ≤ z.2}) atTop (𝓝 0) := by
  apply (copyThreshold h a hq).congr'
  refine Eventually.of_forall fun n => ?_
  have right := replicaLaw (μ := μ) n q
  have left := sourceLaw (μ := μ) n hq
  dsimp only
  rw [← right, ← left, map_measureReal_apply measurable_fst measurableSet_Ici,
    map_measureReal_apply measurable_snd measurableSet_Ici]
  exact disagreement _ _

end Graviterra.Harmonic
#print axioms Graviterra.Harmonic.scoreMoment
#print axioms Graviterra.Harmonic.jointCost
#print axioms Graviterra.Harmonic.sourceLaw
#print axioms Graviterra.Harmonic.replicaLaw
#print axioms Graviterra.Harmonic.cost
#print axioms Graviterra.Harmonic.copyThreshold
#print axioms Graviterra.Harmonic.copyThresholds
#print axioms Graviterra.Harmonic.copyDistance
