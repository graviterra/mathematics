import TetraStereo.Combinatorics.GridPathLimit
import TetraStereo.Combinatorics.GridPathLayers

/-!
# Lower semicontinuity and metric convergence

The area formula expresses squared distance as the integral of a
nonnegative function of finitely many cut ranks at each threshold
pair. Fatou therefore controls the cost at the limiting cuts. For
a Cauchy sequence this gives convergence in the flag metric. No joint
Gaussian law or common probability space is needed.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory RankForcing RankForcing.Table SignedOrbit SignedSelection
  LayerArea Replication
open scoped Topology ENNReal
noncomputable section
variable {S : Rules} {X Y : ℕ → Flag (termRank S)} {A B : Flag (termRank S)}
local notation "G" => realized S

theorem CutsTo.marginal (x : CutsTo X A) (t : ℝ) :
    Tendsto (fun n => (termRank S).r ((X n).cut t)) atTop (𝓝 ((termRank S).r (A.cut t))) := by
  simpa only [inf_idem] using x.joint x t t

theorem CutsTo.cost (x : CutsTo X A) (y : CutsTo Y B) (w : Plane) :
    Tendsto (fun n => LayerArea.cost (X n) (Y n) w) atTop (𝓝 (LayerArea.cost A B w)) := by
  have c {F H : ℕ → Flag (termRank S)} {a b : Flag (termRank S)}
      (f : CutsTo F a) (h : CutsTo H b) :
      Tendsto (fun n => oriented (F n) (H n) w) atTop (𝓝 (oriented a b w)) :=
    ENNReal.tendsto_ofReal ((f.marginal _).sub (f.joint h _ _))
  exact (c x y).add (c y x)

theorem CutsTo.fatou (x : CutsTo X A) (y : CutsTo Y B) :
    ENNReal.ofReal (sq (G) A B) ≤
      liminf (fun n => ENNReal.ofReal (sq (G) (X n) (Y n))) atTop := by
  have f := lintegral_liminf_le (μ := area) (fun n => measurable_cost (X n) (Y n) (G))
  simp_rw [(x.cost y _).liminf_eq, cost_eq _ _ (G)] at f
  exact f

theorem CutsTo.bound (x : CutsTo X A) (y : CutsTo Y B) {r : ℝ} (hr : 0 ≤ r)
    (h : ∃ᶠ n in atTop, sq (G) (X n) (Y n) ≤ r) :
    sq (G) A B ≤ r := by
  apply (ENNReal.ofReal_le_ofReal_iff hr).mp
  exact (x.fatou y).trans (liminf_le_of_frequently_le'
    (h.mono (fun _ le => ENNReal.ofReal_le_ofReal le)))

theorem CutsTo.sq_limit (x : CutsTo X A)
    (c : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, sq (G) (X i) (X j) < ε) :
    Tendsto (fun i => sq (G) (X i) A) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨k,hk⟩ := c _ (half_pos he)
  refine ⟨k,fun i hi => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (cost_nonneg _ _ _)]
  refine lt_of_le_of_lt ((CutsTo.fixed (X i)).bound x (half_pos he).le ?_) (half_lt_self he)
  exact ((eventually_ge_atTop k).mono fun j hj => (hk i hi j hj).le).frequently

theorem unitMetricLimit (u : ∀ i, Normal (X i) 1)
    (c : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, sq (G) (X i) (X j) < ε) :
    ∃ A, Normal A 1 ∧ CutsTo X A ∧ Tendsto (fun n => sq (G) (X n) A) atTop (𝓝 0) := by
  obtain ⟨A,m,x⟩ := unitCutLimit u c
  exact ⟨A,m,x,x.sq_limit c⟩

#print axioms CutsTo.marginal
#print axioms CutsTo.cost
#print axioms CutsTo.fatou
#print axioms CutsTo.bound
#print axioms CutsTo.sq_limit
#print axioms unitMetricLimit
end
end Graviterra.GridMetric
