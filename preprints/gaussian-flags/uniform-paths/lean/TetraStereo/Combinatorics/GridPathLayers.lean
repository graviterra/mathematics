import TetraStereo.Combinatorics.GridMetricFlag

/-!
# The distance as an area in the plane of thresholds

The squared difference of two scores is the area of the half-open
square between them. A threshold pair belongs to that square exactly
when one score reaches the higher threshold and the other misses the
lower one. The two disjoint orientations give nonnegative differences
of ranks. This calculation allows atoms at either endpoint.
-/
namespace Graviterra.GridMetric
open MeasureTheory Replication Set
open scoped ENNReal
noncomputable section
namespace LayerArea

def area : Measure Plane := (volume : Measure ℝ).prod (volume : Measure ℝ)
instance : SFinite area := by unfold area; infer_instance

private def square (a b : ℝ) := Ioc a b ×ˢ Ioc a b

private def layers (z w : Plane) : ℝ≥0∞ :=
  (square z.2 z.1).indicator 1 w + (square z.1 z.2).indicator 1 w

private lemma measurable_layers : Measurable (Function.uncurry layers) := by
  change Measurable (fun u : Plane × Plane => layers u.1 u.2)
  simp only [layers,square,Set.indicator,mem_prod,mem_Ioc,Pi.one_apply]
  apply Measurable.add <;> apply Measurable.ite
  all_goals measurability

private lemma msquare (a b : ℝ) : MeasurableSet (square a b) :=
  measurableSet_Ioc.prod measurableSet_Ioc

private lemma layer_integral (z : Plane) :
    ∫⁻ w, layers z w ∂area = ENNReal.ofReal ((z.1-z.2)^2) := by
  unfold layers
  rw [lintegral_add_left (f := (square z.2 z.1).indicator 1) (measurable_const.indicator (msquare _ _)),
      lintegral_indicator_one (msquare _ _), lintegral_indicator_one (msquare _ _)]
  simp only [area,square,Measure.prod_prod,Real.volume_Ioc]
  rcases le_total z.2 z.1 with h|h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), zero_mul, add_zero,
        pow_two, ENNReal.ofReal_mul (sub_nonneg.mpr h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), zero_mul, zero_add,
        ← neg_sub z.2 z.1, neg_sq, pow_two, ENNReal.ofReal_mul (sub_nonneg.mpr h)]

private def xpos (p : ℝ) := {z : Plane | p ≤ z.1}
private def ypos (p : ℝ) := {z : Plane | p ≤ z.2}

private lemma mx (p : ℝ) : MeasurableSet (xpos p) :=
  measurableSet_le measurable_const measurable_fst
private lemma my (p : ℝ) : MeasurableSet (ypos p) :=
  measurableSet_le measurable_const measurable_snd

private lemma at_threshold (μ : Measure Plane) (w : Plane) :
    ∫⁻ z, layers z w ∂μ =
      μ (xpos (max w.1 w.2) \ ypos (min w.1 w.2)) +
      μ (ypos (max w.1 w.2) \ xpos (min w.1 w.2)) := by
  have e : (fun z => layers z w) =
      fun z => (xpos (max w.1 w.2) \ ypos (min w.1 w.2)).indicator 1 z +
        (ypos (max w.1 w.2) \ xpos (min w.1 w.2)).indicator 1 z := by
    funext z
    have r (a b : ℝ) : w ∈ square a b ↔ max w.1 w.2 ≤ b ∧ ¬ min w.1 w.2 ≤ a := by
      simp only [square,mem_prod,mem_Ioc,max_le_iff,not_le,lt_min_iff]
      tauto
    simp only [layers,Set.indicator,r,mem_diff,xpos,ypos,mem_setOf_eq,Pi.one_apply]
  rw [e,lintegral_add_left (f := (xpos (max w.1 w.2) \ ypos (min w.1 w.2)).indicator 1) (measurable_const.indicator ((mx _).diff (my _))),
      lintegral_indicator_one ((mx _).diff (my _)),lintegral_indicator_one ((my _).diff (mx _))]

variable {L : Type*} [CompleteLattice L] {R : Rank L} (A B : Flag R)

def oriented (w : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (R.r (A.cut (max w.1 w.2)) -
    R.r (A.cut (max w.1 w.2) ⊓ B.cut (min w.1 w.2)))

def cost (w : Plane) := oriented A B w + oriented B A w

variable (G : Geometry R)
private lemma diff_mass (μ : Measure Plane) [IsProbabilityMeasure μ]
    (s t : Set Plane) (m : MeasurableSet t) :
    μ (s \ t) = ENNReal.ofReal (μ.real s - μ.real (s ∩ t)) := by
  rw [← measureReal_diff_add_inter (μ := μ) (s := s) m,add_sub_cancel_right,ofReal_measureReal]

include G in
private lemma at_ranks (w : Plane) :
    ∫⁻ z, layers z w ∂law G A B = cost A B w := by
  rw [at_threshold,diff_mass _ _ _ (my _),diff_mass _ _ _ (mx _),
      inter_comm (ypos _)]
  unfold cost oriented
  rw [inf_comm (B.cut _), xmass G A B,ymass G A B,joint G A B,joint G A B]
  rfl

private lemma finite_law (μ : Measure Plane) [IsProbabilityMeasure μ] : SFinite μ := by
  haveI : IsFiniteMeasure μ := ⟨measure_univ.trans_lt ENNReal.one_lt_top⟩
  haveI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  infer_instance

include G in
theorem measurable_cost : Measurable (cost A B) := by
  haveI : SFinite (law G A B) := finite_law (law G A B)
  rw [← funext (at_ranks A B G)]
  exact measurable_layers.lintegral_prod_left

theorem cost_eq :
    ∫⁻ w, cost A B w ∂area = ENNReal.ofReal (sq G A B) := by
  have i : Integrable (fun z => (z.1-z.2)^2) (law G A B) :=
    ((leftLp G A B).sub (rightLp G A B)).integrable_sq
  haveI : SFinite (law G A B) := finite_law (law G A B)
  rw [← funext (at_ranks A B G),
      ← lintegral_lintegral_swap measurable_layers.aemeasurable,
      sq,ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr (fun z => layer_integral z)

#print axioms measurable_cost
#print axioms cost_eq
end LayerArea
end
end Graviterra.GridMetric
