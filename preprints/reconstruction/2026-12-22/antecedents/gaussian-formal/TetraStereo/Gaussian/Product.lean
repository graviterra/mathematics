import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Filter Topology MeasureTheory
namespace Gaussian.Product

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The two offset identities concern the rounded global score and the
rounding error of the second marginal. The last inequality is the finite-grid
cost estimate with the local triangle inequality applied. -/
structure Grid (μ : Measure Ω) (h k t ε I : ℝ) where
  rounded : Ω → ℝ
  loss : Ω → ℝ
  cost : Ω → ℝ
  intR : Integrable rounded μ
  intL : Integrable loss μ
  intC : Integrable cost μ
  unbiased : (∫ r, rounded r ∂μ) = h
  half : (∫ r, loss r ∂μ) = ε / 2
  unfoldGrid : (∫ r, cost r ∂μ) = I / ε
  charge : ∀ r, rounded r ≤ k + loss r + cost r / t

theorem grid_bound [IsProbabilityMeasure μ] {h k t ε I : ℝ}
    (g : Grid μ h k t ε I) : h - k ≤ ε / 2 + I / ε / t := by
  have aux := integral_mono g.intR
    (((integrable_const k).add g.intL).add (g.intC.div_const t)) g.charge
  rw [integral_add' ((integrable_const k).add g.intL) (g.intC.div_const t),
    integral_add' (integrable_const k) g.intL, integral_div, g.unbiased, g.half,
    g.unfoldGrid, integral_const, probReal_univ, one_smul] at aux
  linarith

theorem square_bound [IsProbabilityMeasure μ] {h k t I : ℝ} (ht : 0 < t)
    (hk : k ≤ h) (hi : 0 ≤ I)
    (grids : ∀ ε > 0, Nonempty (Grid μ h k t ε I)) :
    t * (h - k)^2 ≤ 2 * I := by
  rcases eq_or_lt_of_le hk with e|e
  · rw [e, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  obtain ⟨g⟩ := grids (h-k) (sub_pos.mpr e)
  have hb := grid_bound g
  have h' : (h - k) / 2 * t * (h - k) ≤ I :=
    (le_div_iff₀ (sub_pos.mpr e)).mp ((le_div_iff₀ ht).mp (by linarith))
  linarith

variable {ι : Type*}

theorem weighted_budget (w : ι → ℝ) (D : ι → Ω → ℝ) (b : Ω → ℝ)
    (intD : ∀ i, Integrable (D i) μ) (intB : Integrable b μ)
    (cost : ∀ s : Finset ι, ∀ a, ∑ i ∈ s, w i * D i a ≤ b a)
    (s : Finset ι) :
    ∑ i ∈ s, w i * (∫ a, D i a ∂μ) ≤ ∫ a, b a ∂μ := by
  have hi := fun i (_ : i ∈ s) => (intD i).const_mul (w i)
  have h := integral_mono (integrable_finset_sum s hi) intB (cost s)
  rw [integral_finset_sum s hi] at h
  simpa only [integral_const_mul] using h

#print axioms square_bound
#print axioms weighted_budget

variable {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ} [IsProbabilityMeasure ν]

/-- A finite-sum version of the product inequality suffices. We use a
generic family of positive weights, instantiated by log p in the paper. -/
structure Data (μ : Measure Ω) (ν : Measure Γ) (ι : Type*) where
  weight : ι → ℝ
  positive : ∀ i, 0 < weight i
  defect : ι → Ω → ℝ
  nonneg : ∀ i a, 0 ≤ defect i a
  measurable : ∀ i, Integrable (defect i) μ
  budget : Ω → ℝ
  finite : Integrable budget μ
  cutCost : ∀ s : Finset ι, ∀ a, ∑ i ∈ s, weight i * defect i a ≤ budget a
  h : ℝ
  k : ι → ℝ → ℝ
  contract : ∀ i t, 0 < t → k i t ≤ h
  grids : ∀ i t ε, 0 < t → 0 < ε →
    Nonempty (Grid ν h (k i t) t ε (∫ x, defect i x ∂μ))

namespace Data
variable (p : Data μ ν ι)
def total := ∫ a, p.budget a ∂μ

def energy (t : ℝ) (i : ι) := p.weight i * (p.h - p.k i t)^2

theorem bound {t : ℝ} (ht : 0 < t) (s : Finset ι) :
    ∑ i ∈ s, p.energy t i ≤ 2 * p.total / t := by
  apply (le_div_iff₀ ht).2
  have h := weighted_budget p.weight p.defect p.budget p.measurable p.finite p.cutCost s
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb := square_bound ht (p.contract i t ht) (integral_nonneg (p.nonneg i))
    (fun ε hε => p.grids i t ε ht hε)
  unfold energy
  linarith only [mul_le_mul_of_nonneg_left hb (p.positive i).le]

theorem product_estimate {t : ℝ} (ht : 0 < t) :
    Summable (p.energy t) ∧ ∑' i, p.energy t i ≤ 2 * p.total / t := by
  have nn : 0 ≤ p.energy t := fun i => mul_nonneg (p.positive i).le (sq_nonneg _)
  exact ⟨summable_of_sum_le nn (p.bound ht), Real.tsum_le_of_sum_le nn (p.bound ht)⟩

theorem one_place (i : ι) {t : ℝ} (ht : 0 < t) :
    (p.h - p.k i t)^2 ≤ 2 * p.total / (t * p.weight i) := by
  have hb := p.bound ht {i}
  rw [Finset.sum_singleton, energy, mul_comm] at hb
  rw [← div_div, le_div_iff₀ (p.positive i)]
  exact hb

#print axioms product_estimate

theorem recover {κ : Type*} {l : Filter κ} (i : κ → ι) (t : κ → ℝ)
    (ht : ∀ᶠ j in l, 0 < t j)
    (growth : Tendsto (fun j => t j * p.weight (i j)) l atTop) :
    Tendsto (fun j => p.k (i j) (t j)) l (𝓝 p.h) := by
  have small : Tendsto (fun j => 2 * p.total / (t j * p.weight (i j))) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop growth
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [ht, (tendsto_order.1 small).2 (ε^2) (sq_pos_of_pos he)] with j hj h
  rw [Real.dist_eq, abs_lt]
  have less := lt_of_le_of_lt (p.one_place (i j) hj) h
  constructor
  · nlinarith
  · linarith [p.contract (i j) (t j) hj]

/-- Extraction from the directed comparison with a centered normal
difference. The positive-part identity is an explicit input. -/
theorem pairing {κ : Type*} {l : Filter κ} (i : κ → ι) (t : κ → ℝ)
    (ht : ∀ᶠ j in l, 0 < t j)
    (growth : Tendsto (fun j => t j * p.weight (i j)) l atTop)
    (a b cov constant : ℝ) (law : 2 * constant * p.h^2 = a^2 + b^2 - 2 * cov) :
    Tendsto (fun j => (a^2 + b^2)/2 - constant * (p.k (i j) (t j))^2) l (𝓝 cov) := by
  have e : (a^2 + b^2)/2 - constant * p.h^2 = cov := by linarith
  rw [← e]
  exact tendsto_const_nhds.sub (((p.recover i t ht growth).pow 2).const_mul constant)

#print axioms recover
#print axioms pairing
end Data
end Gaussian.Product
