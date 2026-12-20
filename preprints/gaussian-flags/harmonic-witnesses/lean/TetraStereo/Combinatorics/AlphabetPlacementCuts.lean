import TetraStereo.Combinatorics.AlphabetPlacementDiagram
import TetraStereo.Combinatorics.AlphabetCut
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# From the actual metric to the actual cut ranks

At positive limiting variance all thresholds have one common summable
estimate. At zero variance the two cuts agree if both laws are point
masses at zero. Mere convergence of variances to zero does not suffice.
-/
namespace Graviterra.AlphabetPlacement
open GridMetric Alphabet MeasureTheory ProbabilityTheory Filter Set Real Replication
open scoped NNReal Topology
noncomputable section
variable {L : Type} [CompleteLattice L] {R : Rank L} (G : Geometry R)
  (A B : GridMetric.Flag R)

/-- The first marginal alone determines the window bound. -/
theorem leftLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ t, R.r (A.cut t) = μ.real (Ici t)) :
    (law G A B).map Prod.fst = μ := by
  apply Measure.ext_of_Ici
  intro t
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((law G A B).map Prod.fst).real (Ici t) = μ.real (Ici t)
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← h, xmass G A B]
  rfl

def cutGap (a : ℝ) :=
  R.r (A.cut a) + R.r (B.cut a) - 2 * R.r (A.cut a ⊓ B.cut a)

theorem gapLaw (a : ℝ) : cutGap A B a = cutLoss (law G A B) Prod.fst Prod.snd a := by
  unfold cutGap cutLoss
  rw [xmass G A B, ymass G A B, joint G A B]

theorem gaussianGap {v : ℝ≥0} {b V T : ℝ} {k : ℕ}
    (hb : 0 < b) (hv : b ≤ (v : ℝ))
    (marginal : ∀ t, R.r (A.cut t) = (gaussianReal 0 v).real (Ici t))
    (bound : sq G A B ≤ 2 * V * T^2 / √((2^k:ℕ):ℝ)) (a : ℝ) :
    cutGap A B a ≤ (2 * (√(2 * π * b))⁻¹ + 2 * V * T^2) * rate^k := by
  have hv' : 0 < (v : ℝ) := hb.trans_le hv
  have hv0 : v ≠ 0 := ne_of_gt (show 0 < v from hv')
  have hp : (√(2 * π * (v:ℝ)))⁻¹ ≤ (√(2 * π * b))⁻¹ :=
    inv_anti₀ (by positivity) (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv (by positivity)))
  rw [gapLaw G]
  refine gaussianStep measurable_fst measurable_snd
    ((leftLp G A B).sub (rightLp G A B)).integrable_sq a 0 hv' (by positivity) hp ?_ bound
  intro s t
  rw [← map_measureReal_apply measurable_fst measurableSet_Icc, leftLaw G A B marginal,
    measureReal_def, gaussianReal_apply_eq_integral 0 hv0,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  rfl

theorem eventualGap (X Y : ℕ → GridMetric.Flag R) (v : ℕ → ℝ≥0) {w V T : ℝ}
    (hw : 0 < w) (hv : Tendsto (fun k => (v k : ℝ)) atTop (𝓝 w))
    (marginal : ∀ k t, R.r ((X k).cut t) = (gaussianReal 0 (v k)).real (Ici t))
    (bound : ∀ k, sq G (X k) (Y k) ≤ 2 * V * T^2 / √((2^k:ℕ):ℝ)) :
    ∀ᶠ k in atTop, ∀ a, cutGap (X k) (Y k) a ≤
      (2 * (√(2 * π * (w / 2)))⁻¹ + 2 * V * T^2) * rate^k := by
  filter_upwards [hv.eventually (lt_mem_nhds (half_lt_self hw))] with k hk
  exact gaussianGap G (X k) (Y k) (half_pos hw) (le_of_lt hk) (marginal k) (bound k)

theorem gaussianEnergy {v : ℝ≥0}
    (marginal : ∀ t, R.r (A.cut t) = (gaussianReal 0 v).real (Ici t)) :
    sq G A (origin G) = (v:ℝ) := by
  rw [energy G A (μ := gaussianReal 0 v) measurable_id' marginal,
    ← variance_fun_id_gaussianReal (μ := 0) (v := v),
    variance_eq_integral measurable_id'.aemeasurable,
    integral_id_gaussianReal]
  simp

include G in
theorem zeroGap
    (hx : ∀ t, R.r (A.cut t) = (gaussianReal 0 0).real (Ici t))
    (hy : ∀ t, R.r (B.cut t) = (gaussianReal 0 0).real (Ici t)) (a : ℝ) :
    cutGap A B a = 0 := by
  have x := (sq_sep G A (origin G)).mp (gaussianEnergy G A hx)
  have y := (sq_sep G B (origin G)).mp (gaussianEnergy G B hy)
  simp [cutGap,x,y,two_mul]

#print axioms leftLaw
#print axioms gapLaw
#print axioms gaussianGap
#print axioms eventualGap
#print axioms gaussianEnergy
#print axioms zeroGap
end
end Graviterra.AlphabetPlacement
