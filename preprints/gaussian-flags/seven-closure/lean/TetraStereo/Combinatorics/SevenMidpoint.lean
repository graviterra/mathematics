import TetraStereo.Combinatorics.SevenModel
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.BigOperators.Module
import Mathlib.LinearAlgebra.Pi

namespace Graviterra.Midpoint

/-- Grow a chain in decreasing order of score. The last site's marginal is
maximal on the entire preceding set, by supermodularity. -/
private theorem greedy_on_finset {ι : Type} (f : Set ι → ℝ) (h0 : f ∅ = 0)
    (hm : Monotone f) (hs : ∀ A B, f A + f B ≤ f (A ∩ B) + f (A ∪ B))
    (z : ι → ℝ) (s : Finset ι) :
    ∃ b : ι → ℝ, (∀ i, 0 ≤ b i) ∧ (∑ i ∈ s, b i) = f ↑s ∧
      (∀ A : Set ι, f (↑s ∩ A) ≤ ∑ i ∈ s, A.indicator b i) ∧
      (∀ t : ℝ, (∑ i ∈ s, {i | t ≤ z i}.indicator b i) = f (↑s ∩ {i | t ≤ z i})) := by
  classical
  induction s using Finset.induction_on_min_value z with
  | h0 => exact ⟨fun _ => 0, by simp [h0]⟩
  | step a s ha hz ih =>
    obtain ⟨b, hb, hsum, hdom, ht⟩ := ih
    let c : ι → ℝ := fun i => if i = a then f (insert a ↑s) - f ↑s else b i
    have ca : c a = f (insert a ↑s) - f ↑s := if_pos rfl
    have cb (i : ι) (hi : i ∈ s) : c i = b i :=
      if_neg (show i ≠ a from fun e => ha (e ▸ hi))
    have split_sum (A : Set ι) :
        (∑ i ∈ insert a s, A.indicator c i) =
          A.indicator c a + ∑ i ∈ s, A.indicator b i := by
      rw [Finset.sum_insert ha]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        by_cases hiA : i ∈ A <;> simp [hiA, cb i hi]
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = a
      · rw [h, ca]
        exact sub_nonneg.mpr (hm (Set.subset_insert a ↑s))
      · simpa [c, h] using hb i
    · rw [Finset.sum_insert ha, ca, Finset.sum_congr rfl cb, hsum,
        sub_add_cancel, Finset.coe_insert]
    · intro A
      rw [split_sum, Finset.coe_insert]
      by_cases h : a ∈ A
      · rw [Set.indicator_of_mem h, ca, Set.insert_inter_of_mem h]
        have hsub : (↑s : Set ι) ∩ A ⊆ ↑s := Set.inter_subset_left
        have hsuper := hs (insert a (↑s ∩ A)) ↑s
        rw [Set.insert_inter_of_notMem (show a ∉ (↑s : Set ι) from ha),
          Set.inter_eq_self_of_subset_left hsub, Set.insert_union,
          Set.union_eq_self_of_subset_left hsub] at hsuper
        linarith only [hsuper, hdom A]
      · rw [Set.indicator_of_notMem h, zero_add, Set.insert_inter_of_notMem h]
        exact hdom A
    · intro t
      rw [split_sum, ht, Finset.coe_insert]
      by_cases h : a ∈ {i | t ≤ z i}
      · have hsub : (↑s : Set ι) ⊆ {i | t ≤ z i} :=
          fun i hi => le_trans (show t ≤ z a from h) (hz i hi)
        rw [Set.indicator_of_mem h, ca, Set.inter_eq_self_of_subset_left hsub,
          Set.inter_eq_self_of_subset_left (Set.insert_subset h hsub), sub_add_cancel]
      · rw [Set.indicator_of_notMem h, zero_add, Set.insert_inter_of_notMem h]

/-- A normalized monotone supermodular function has an additive majorant
tight on every upper level set of any prescribed score, including ties. -/
theorem greedy_core {ι : Type} [Fintype ι] (f : Set ι → ℝ) (h0 : f ∅ = 0)
    (hm : Monotone f) (hs : ∀ A B, f A + f B ≤ f (A ∩ B) + f (A ∪ B))
    (z : ι → ℝ) :
    ∃ b : ι → ℝ, (∀ i, 0 ≤ b i) ∧ (∑ i, b i) = f Set.univ ∧
      (∀ A : Set ι, f A ≤ ∑ i, A.indicator b i) ∧
      (∀ t : ℝ, (∑ i, {i | t ≤ z i}.indicator b i) = f {i | t ≤ z i}) := by
  simpa only [Finset.coe_univ, Set.univ_inter] using greedy_on_finset f h0 hm hs z Finset.univ

end Graviterra.Midpoint

/-!
# Finite signed staircases

The truncation level and the inverse mesh increase together. The quadratic error
estimate applies even outside the grid. A separate linear bound gives a common
integrable majorant when both arguments are square-integrable.
-/
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Graviterra.Midpoint

def qCut (n : ℕ) (i : Fin (2*n*n)) : ℝ :=
  -(n : ℝ) + ((i.val : ℝ) + 1) / n

def Q (n : ℕ) (x : ℝ) : ℝ :=
  -(n : ℝ) + ∑ i : Fin (2*n*n), (1 / (n : ℝ)) * (if qCut n i ≤ x then (1 : ℝ) else 0)

private def qSum (a d x : ℝ) (m : ℕ) : ℝ :=
  a + ∑ i ∈ Finset.range m, d * (if a + ((i : ℝ) + 1) * d ≤ x then (1 : ℝ) else 0)

private theorem qSum_bounds (a d x : ℝ) (hd : 0 ≤ d) (m : ℕ) :
    a ≤ qSum a d x m ∧ qSum a d x m ≤ a + (m : ℝ) * d ∧
    qSum a d x m ≤ max a x ∧ min (x - d) (a + (m : ℝ) * d) ≤ qSum a d x m := by
  induction m with
  | zero => simp [qSum]
  | succ m ih =>
    have hs : qSum a d x (m + 1) = qSum a d x m +
        d * (if a + ((m : ℝ) + 1) * d ≤ x then (1 : ℝ) else 0) := by
      rw [qSum, qSum, Finset.sum_range_succ, add_assoc]
    obtain ⟨hl, hu, hx, hy⟩ := ih
    rw [hs, Nat.cast_succ]
    by_cases h : a + ((m : ℝ) + 1) * d ≤ x
    · rw [if_pos h, mul_one]
      rw [min_eq_right (by linarith : a + (m : ℝ) * d ≤ x - d)] at hy
      refine ⟨by linarith, by linarith, le_trans ?_ (le_max_right _ _),
        le_trans (min_le_right _ _) ?_⟩ <;> linarith
    · rw [if_neg h, mul_zero, add_zero]
      rw [min_eq_left (by linarith : x - d ≤ a + (m : ℝ) * d)] at hy
      exact ⟨hl, by linarith, hx, le_trans (min_le_left _ _) hy⟩

private theorem Q_bounds (n : ℕ) (x : ℝ) :
    -(n : ℝ) ≤ Q n x ∧ Q n x ≤ n ∧
    Q n x ≤ max (-(n : ℝ)) x ∧ min (x - 1 / n) (n : ℝ) ≤ Q n x := by
  have h : Q n x = qSum (-(n : ℝ)) (1/n) x (2*n*n) := by
    unfold Q qCut qSum
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [div_eq_mul_inv, one_mul]
  have hcap : -(n : ℝ) + ((2*n*n : ℕ) : ℝ) * (1/(n : ℝ)) = n := by
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      push_cast
      field_simp
      ring
  have hb := qSum_bounds (-(n : ℝ)) (1/n) x (by positivity) (2*n*n)
  rwa [hcap, ← h] at hb

theorem abs_Q_le (n : ℕ) (x : ℝ) : |Q n x| ≤ n :=
  abs_le.mpr ⟨(Q_bounds n x).1, (Q_bounds n x).2.1⟩

theorem abs_Q_le_add_one (n : ℕ) (x : ℝ) : |Q n x| ≤ |x| + 1 := by
  obtain ⟨_, _, hu, hl⟩ := Q_bounds n x
  have hd : (1 : ℝ) / n ≤ 1 := by
    cases n with
    | zero => simp
    | succ n => rw [div_le_iff₀ (by positivity)]; simp
  apply abs_le.mpr
  constructor
  · exact le_trans (le_min (by linarith [neg_le_abs x])
      (by linarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) n])) hl
  · exact le_trans hu (max_le (by linarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) n])
      (by linarith [le_abs_self x]))

theorem Q_error {n : ℕ} (hn : 0 < n) (x : ℝ) :
    |Q n x - x| ≤ 1 / (n : ℝ) + x^2 / n := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd : (0 : ℝ) ≤ 1 / n := by positivity
  have hs : (0 : ℝ) ≤ x ^ 2 / n := by positivity
  have h₁ : x - (n : ℝ) ≤ x ^ 2 / n := by
    rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg (x - n)]
  have h₂ : -(n : ℝ) - x ≤ x ^ 2 / n := by
    rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg (x + n)]
  obtain ⟨_, _, hu, hl⟩ := Q_bounds n x
  apply abs_le.mpr
  constructor
  · apply (le_sub_iff_add_le).mpr
    exact le_trans (le_min (by linarith) (by linarith)) hl
  · apply (sub_le_iff_le_add).mpr
    exact le_trans hu (max_le (by linarith) (by linarith))

theorem tendsto_Q (x : ℝ) : Tendsto (fun n => Q n x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (1 + x^2))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Real.norm_eq_abs, add_div]
  exact Q_error hn x

theorem measurable_Q (n : ℕ) : Measurable (Q n) := by
  unfold Q
  refine measurable_const.add (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_)
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P X : Ω → ℝ}

theorem integrable_Q_mul (hP : Measurable P) (hX : Integrable X μ) (n : ℕ) :
    Integrable (fun u => Q n (P u) * X u) μ := by
  apply hX.bdd_mul (c := (n : ℝ)) ((measurable_Q n).comp hP).aestronglyMeasurable
  exact ae_of_all μ fun u => by rw [Real.norm_eq_abs]; exact abs_Q_le n (P u)

variable [IsFiniteMeasure μ]

theorem integrable_Q (hP : Measurable P) (n : ℕ) : Integrable (fun u => Q n (P u)) μ := by
  apply Integrable.of_bound ((measurable_Q n).comp hP).aestronglyMeasurable (n : ℝ)
  exact ae_of_all μ fun u => by rw [Real.norm_eq_abs]; exact abs_Q_le n (P u)

private theorem qProduct_bound {a b p x : ℝ} (ha : |a| ≤ |p| + 1) (hb : |b| ≤ |x| + 1) :
    ‖a * b‖ ≤ p^2 + x^2 + 2 := by
  rw [Real.norm_eq_abs, abs_mul]
  refine le_trans (mul_le_mul ha hb (abs_nonneg _) (by positivity)) ?_
  nlinarith [sq_abs p, sq_abs x, sq_nonneg (|p| - |x|), sq_nonneg (|p| - 1),
    sq_nonneg (|x| - 1)]

theorem tendsto_integral_Q_mul (hP : Measurable P) (hX : Measurable X)
    (hP2 : Integrable (fun u => P u ^ 2) μ) (hX2 : Integrable (fun u => X u ^ 2) μ) :
    Tendsto (fun n => ∫ u, Q n (P u) * X u ∂μ) atTop (𝓝 (∫ u, P u * X u ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun u => P u ^ 2 + X u ^ 2 + 2)
  · exact fun n => (((measurable_Q n).comp hP).mul hX).aestronglyMeasurable
  · exact (hP2.add hX2).add (integrable_const _)
  · exact fun n => ae_of_all μ fun u => qProduct_bound (abs_Q_le_add_one n (P u))
      (by linarith : |X u| ≤ |X u| + 1)
  · exact ae_of_all μ fun u => (tendsto_Q (P u)).mul tendsto_const_nhds

theorem tendsto_integral_Q_mul_Q (hP : Measurable P) (hX : Measurable X)
    (hP2 : Integrable (fun u => P u ^ 2) μ) (hX2 : Integrable (fun u => X u ^ 2) μ) :
    Tendsto (fun n => ∫ u, Q n (P u) * Q n (X u) ∂μ) atTop (𝓝 (∫ u, P u * X u ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun u => P u ^ 2 + X u ^ 2 + 2)
  · exact fun n => (((measurable_Q n).comp hP).mul
      ((measurable_Q n).comp hX)).aestronglyMeasurable
  · exact (hP2.add hX2).add (integrable_const _)
  · exact fun n => ae_of_all μ fun u => qProduct_bound (abs_Q_le_add_one n (P u))
      (abs_Q_le_add_one n (X u))
  · exact ae_of_all μ fun u => (tendsto_Q (P u)).mul (tendsto_Q (X u))

end Graviterra.Midpoint
namespace Graviterra.Midpoint
noncomputable section
/-- Signed staircase integral of a set function against upper level sets. -/
def layer {ι : Type} (f : Set ι → ℝ) (n : ℕ) (x : ι → ℝ) : ℝ :=
  -(n : ℝ) * f Set.univ + ∑ i : Fin (2*n*n), (1 / (n : ℝ)) * f {j | qCut n i ≤ x j}

private theorem layer_linear {ι : Type} [Fintype ι] (b : ι → ℝ) (n : ℕ) (x : ι → ℝ) :
    layer (fun A => ∑ j, A.indicator b j) n x = ∑ j, b j * Q n (x j) := by
  simp only [layer, Q, Set.indicator_univ, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : qCut n i ≤ x j <;> simp [h, mul_comm]

/-- Exactness on the midpoint thresholds allows us to estimate both endpoints
with the same nonnegative weights. The loss only comes from the mesh error. -/
theorem layer_bound {ι : Type} [Fintype ι] (f : Set ι → ℝ) (h0 : f ∅ = 0)
    (hm : Monotone f) (hs : ∀ A B, f A + f B ≤ f (A ∩ B) + f (A ∪ B))
    (c : ℝ) (hb : ∀ j : ι, f Set.univ - f {k | k ≠ j} ≤ c)
    (n : ℕ) (hn : 0 < n) (x y z : ι → ℝ) (hz : ∀ i, 2 * z i = x i + y i)
    (hQ : ∀ r : ℝ, |Q n r - r| ≤ 1 / (n : ℝ) + r ^ 2 / n) :
    layer f n x + layer f n y - 2 * layer f n z ≤
      (∑ i, c * (4 + (x i)^2 + (y i)^2 + 2 * (z i)^2)) / n := by
  classical
  obtain ⟨b, hpos, hsum, hdom, ht⟩ := greedy_core f h0 hm hs z
  have hcap (j : ι) : b j ≤ c := by
    have hd := hdom {k | k ≠ j}
    change f {k | k ≠ j} ≤ ∑ k, ({j}ᶜ : Set ι).indicator b k at hd
    have hsing : (∑ k, ({j} : Set ι).indicator b k) = b j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    simp only [Set.indicator_compl, Pi.sub_apply, Finset.sum_sub_distrib, hsum, hsing] at hd
    linarith only [hd, hb j]
  have hmaj (w : ι → ℝ) : layer f n w ≤ ∑ j, b j * Q n (w j) := by
    rw [← layer_linear]
    simp only [layer, Set.indicator_univ, hsum]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hdom _) (by positivity))
  have heq : layer f n z = ∑ j, b j * Q n (z j) := by
    rw [← layer_linear]
    simp only [layer, Set.indicator_univ, hsum, ht]
  calc
    _ ≤ (∑ i, b i * Q n (x i)) + (∑ i, b i * Q n (y i)) -
          2 * (∑ i, b i * Q n (z i)) := by
      rw [heq]
      exact sub_le_sub (add_le_add (hmaj x) (hmaj y)) le_rfl
    _ ≤ _ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : Q n (x i) + Q n (y i) - 2 * Q n (z i) ≤
          (4 + (x i)^2 + (y i)^2 + 2 * (z i)^2) / n := by
        simp only [div_eq_mul_inv] at hQ ⊢
        linarith only [hz i, (abs_le.mp (hQ (x i))).2, (abs_le.mp (hQ (y i))).2,
          (abs_le.mp (hQ (z i))).1]
      calc
        _ = b i * (Q n (x i) + Q n (y i) - 2 * Q n (z i)) := by ring
        _ ≤ b i * ((4 + (x i)^2 + (y i)^2 + 2 * (z i)^2) / n) :=
          mul_le_mul_of_nonneg_left hi (hpos i)
        _ ≤ c * ((4 + (x i)^2 + (y i)^2 + 2 * (z i)^2) / n) :=
          mul_le_mul_of_nonneg_right (hcap i) (by positivity)
        _ = _ := by ring
/-- Logarithmic subgroup size in units of the ambient logarithmic size.
For the trivial group the quotient is zero. -/
def vol {A : Type} [AddCommGroup A] [Finite A] (U : AddSubgroup A) : ℝ :=
  Real.log (Nat.card U) / Real.log (Nat.card A)

section Volume

variable {A : Type} [AddCommGroup A] [Finite A]

theorem vol_top (h : 1 < Nat.card A) : vol (⊤ : AddSubgroup A) = 1 := by
  rw [vol, AddSubgroup.card_top]
  exact div_self (Real.log_pos (by exact_mod_cast h)).ne'

theorem vol_mono : Monotone (vol (A := A)) := by
  intro U V h
  have hA : 1 ≤ Nat.card A := Nat.card_pos
  have hU : 0 < Nat.card U := Nat.card_pos
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hA))
  exact Real.log_le_log (by exact_mod_cast hU) (by exact_mod_cast AddSubgroup.card_le_of_le h)

theorem vol_le_one (U : AddSubgroup A) : vol U ≤ 1 := by
  refine (vol_mono (show U ≤ ⊤ from le_top)).trans ?_
  by_cases h : 1 < Nat.card A
  · exact (vol_top h).le
  · have he : Nat.card A = 1 := le_antisymm (le_of_not_gt h) Nat.card_pos
    simp [vol, he]

open Graviterra.SmallImage.RankMetric in
theorem vol_modular (U V : AddSubgroup A) :
    vol U + vol V = vol (U ⊓ V) + vol (U ⊔ V) := by
  have hc : Nat.card U * Nat.card V =
      Nat.card (U ⊓ V : AddSubgroup A) * Nat.card (U ⊔ V : AddSubgroup A) := by
    rw [count_split U V, count_split (U ⊔ V) V, seen_sum,
      inf_eq_right.mpr (show V ≤ U ⊔ V from le_sup_right)]
    ac_rfl
  have hn (W : AddSubgroup A) : (Nat.card W : ℝ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  unfold vol
  rw [← add_div, ← add_div, ← Real.log_mul (hn U) (hn V),
    ← Real.log_mul (hn (U ⊓ V)) (hn (U ⊔ V)), ← Nat.cast_mul, ← Nat.cast_mul, hc]

/-- Intersect a fixed subgroup with a family preserving intersections.
Modularity gives supermodularity and bounds deletion of a single site. -/
theorem vol_cap {ι : Type} (D : Set ι → AddSubgroup A)
    (h0 : D ∅ = ⊥) (h1 : D Set.univ = ⊤) (hmono : Monotone D)
    (hi : ∀ s t, D (s ∩ t) = D s ⊓ D t)
    (c : ℝ) (hb : ∀ j : ι, vol (D {k | k ≠ j}) = 1 - c) (U : AddSubgroup A) :
    let f := fun s => vol (U ⊓ D s)
    f ∅ = 0 ∧ Monotone f ∧
      (∀ s t, f s + f t ≤ f (s ∩ t) + f (s ∪ t)) ∧
      (∀ j, f Set.univ - f {k | k ≠ j} ≤ c) := by
  dsimp only
  refine ⟨?_, fun _ _ h => vol_mono (inf_le_inf_left U (hmono h)), ?_, ?_⟩
  · simp [vol, h0]
  · intro s t
    rw [vol_modular, hi, ← inf_inf_distrib_left]
    exact add_le_add le_rfl (vol_mono (sup_le
      (inf_le_inf_left U (hmono Set.subset_union_left))
      (inf_le_inf_left U (hmono Set.subset_union_right))))
  · intro j
    rw [h1, inf_top_eq]
    linarith only [vol_modular U (D {k | k ≠ j}), hb j, vol_le_one (U ⊔ D {k | k ≠ j})]

end Volume
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
noncomputable section
variable {L : Type} [Lattice L]
def row (R : L → ℝ) (U : L) (X : ℝ → L) (n : ℕ) :=
  -(n:ℝ)*R U + ∑ i : Fin (2*n*n), (1/(n:ℝ))*R (U ⊓ X (qCut n i))
def marg (R : L → ℝ) (X : ℝ → L) (n : ℕ) :=
  -(n:ℝ) + ∑ i : Fin (2*n*n), (1/(n:ℝ))*R (X (qCut n i))
def cross (R : L → ℝ) (P X : ℝ → L) (k n : ℕ) :=
  -(k:ℝ)*marg R X n + ∑ i : Fin (2*k*k), (1/(k:ℝ))*row R (P (qCut k i)) X n
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Exterior SevenModel SmallImage SmallImage.RankMetric Filter Topology Finset
noncomputable section
abbrev Weight := Fin 3 → ℝ
abbrev Family3 := ℝ → FieldFamily
def mid (w v : Weight) : Weight := fun j => (w j + v j)/2
def energy (w : Weight) := ∑ i, w i * w i
def word (w : Weight) (i : ℕ) (u : Index i) :=
  SignLimits.score w (2*i^4) (axes _ u)

theorem word_mid (w v : Weight) (i : ℕ) (u : Index i) :
    2 * word (mid w v) i u = word w i u + word v i u := by
  unfold word
  rw [← add_scores]
  simp only [SignLimits.score, mid, ← mul_div_assoc, mul_sum, Pi.add_apply]
  congr 1
  exact sum_congr rfl fun _ _ => by ring_nf

theorem word_square (w : Weight) (i : ℕ) (hi : 0 < i) :
    SignLimits.mean (fun j => (word w i j)^2) = energy w := by
  unfold word energy
  simp_rw [sq]
  exact (SignLimits.mean_equiv (axes (2*i^4)) (fun x =>
    SignLimits.score w _ x * SignLimits.score w _ x)).trans
      (SignLimits.score_cov w w (by positivity))

theorem word_zero (w : Weight) (i : ℕ) : SignLimits.mean (word w i) = 0 :=
  (SignLimits.mean_equiv (axes _) (SignLimits.score w _)).trans (SignLimits.score_mean w _)

def stageSet (g : Frames) (i : ℕ) (S : Set (Index i)) : AddSubgroup (Regular Frames i) :=
  blocks fun r : Frames =>
    (SignLimits.coord i (fun x => x ∈ S)).toAddSubgroup.map
      ((viewFrame (r⁻¹*g)).isom i).toAddMonoidHom

theorem in_stage (g : Frames) (i : ℕ) (S : Set (Index i)) (x : Regular Frames i) :
    x ∈ stageSet g i S ↔ ∀ r u, u ∉ S → back g i x r u = 0 := by
  change (∀ r : Frames, (fun u => x (r,u)) ∈ (SignLimits.coord i (fun y => y ∈ S)).toAddSubgroup.map
      ((viewFrame (r⁻¹*g)).isom i).toAddMonoidHom) ↔ _
  simp only [AddSubgroup.mem_map_equiv]
  rfl

theorem stage_mask (g : Frames) (i : ℕ) (P : Scope) :
    stageSet g i {u | P i u} = mask g P i := by
  ext x
  exact in_stage g i _ x

theorem stage_full (g : Frames) (i : ℕ) : stageSet g i Set.univ = ⊤ := by
  apply top_unique
  intro x _
  simp [in_stage]

theorem stage_empty (g : Frames) (i : ℕ) : stageSet g i ∅ = ⊥ := by
  apply bot_unique
  intro x hx
  rw [in_stage] at hx
  show x = 0
  funext p
  rcases p with ⟨r,u⟩
  have e : back g i x r = 0 := funext fun y => hx r y (by simp)
  have h : (fun z => x (r,z)) = 0 :=
    ((viewFrame (r⁻¹*g)).isom i).symm.injective (e.trans (map_zero _).symm)
  exact congrFun h u

theorem stage_mono (g : Frames) (i : ℕ) : Monotone (stageSet g i) := by
  intro A B h x hx
  rw [in_stage] at hx ⊢
  exact fun r u hu => hx r u (fun h' => hu (h h'))

theorem stage_inter (g : Frames) (i : ℕ) (A B : Set (Index i)) :
    stageSet g i (A ∩ B) = stageSet g i A ⊓ stageSet g i B := by
  refine le_antisymm (le_inf (stage_mono g i Set.inter_subset_left)
    (stage_mono g i Set.inter_subset_right)) ?_
  intro x hx
  apply (in_stage g i _ x).mpr
  intro r u hu
  by_cases h : u ∈ A
  · exact (in_stage g i _ x).mp hx.2 r u (fun hb => hu ⟨h,hb⟩)
  · exact (in_stage g i _ x).mp hx.1 r u h

theorem stage_vol (g : Frames) (i : ℕ) (hi : 0 < i) (S : Set (Index i)) [DecidablePred (· ∈ S)] :
    vol (stageSet g i S) = SignLimits.mean (fun u => if u ∈ S then 1 else 0) := by
  let U := SignLimits.coord i (fun x => x ∈ S)
  have hk (r : Frames) : Nat.card (U.toAddSubgroup.map
      ((viewFrame (r⁻¹*g)).isom i).toAddMonoidHom) = Nat.card U :=
    (Nat.card_congr (U.toAddSubgroup.equivMapOfInjective
      ((viewFrame (r⁻¹*g)).isom i).toAddMonoidHom ((viewFrame (r⁻¹*g)).isom i).injective).toEquiv).symm
  exact (together_rate (fun r : Frames => U.toAddSubgroup.map
    ((viewFrame (r⁻¹*g)).isom i).toAddMonoidHom) _ hk).trans
    (SignLimits.coord_rank hi (fun x => x ∈ S))

theorem missing_one (g : Frames) (i : ℕ) (hi : 0 < i) (j : Index i) :
    vol (stageSet g i {k | k ≠ j}) = 1 - 1 / (Fintype.card (Index i) : ℝ) := by
  classical
  rw [stage_vol _ _ hi]
  have e : (fun k : Index i => if k ∈ {k | k ≠ j} then (1:ℝ) else 0) =
      fun k => 1 - (if k=j then (1:ℝ) else 0) := by
    funext k
    by_cases h : k=j <;> simp [h]
  rw [e, SignLimits.mean_sub, SignLimits.mean_one]
  simp [SignLimits.mean]

#print axioms stage_vol
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Exterior SevenModel SmallImage SmallImage.RankMetric Filter Topology Finset
noncomputable section
abbrev localFlag (g : Frames) (w : Weight) (i : ℕ) := fun t => levels g w t i

theorem stage_cut (g : Frames) (w : Weight) (i : ℕ) (t : ℝ) :
    localFlag g w i t = stageSet g i {u | t ≤ word w i u} := by
  unfold localFlag
  rw [level_mask]
  exact (stage_mask g i (passes w t)).symm

theorem stage_layer (g : Frames) (w : Weight) (i n : ℕ) (U : FieldFamily) :
    row vol (U i) (localFlag g w i) n =
    layer (fun S => vol (U i ⊓ stageSet g i S)) n (word w i) := by
  simp only [layer, row,stage_full,inf_top_eq,stage_cut]

def penalty (w v : Weight) : ℝ := 4 + energy w + energy v + 2 * energy (mid w v)
lemma average_constant {ι : Type} [Fintype ι] [Nonempty ι] (r : ℝ) :
    SignLimits.mean (fun _ : ι => r) = r := by
  simp [SignLimits.mean, mul_comm, (show (Fintype.card ι:ℝ) ≠ 0 by positivity)]

theorem stage_bound (g : Frames) (w v : Weight) (i n : ℕ)
    (hi : 0 < i) (hn : 0 < n) (U : FieldFamily) :
    row vol (U i) (localFlag g w i) n + row vol (U i) (localFlag g v i) n -
    2*row vol (U i) (localFlag g (mid w v) i) n ≤ penalty w v / n := by
  obtain ⟨h₀,hm,hs,hb⟩ := vol_cap (stageSet g i) (stage_empty g i) (stage_full g i)
    (stage_mono g i) (stage_inter g i) _ (missing_one g i hi) (U i)
  simp only [stage_layer]
  apply (layer_bound (fun S => vol (U i ⊓ stageSet g i S)) h₀ hm hs _ hb n hn
    _ _ _ (word_mid w v i) (Q_error hn)).trans
  apply le_of_eq
  congr 1
  rw [← mul_sum,one_div,← div_eq_inv_mul]
  change SignLimits.mean (fun j => 4 + (word w i j)^2 + (word v i j)^2 +
    2 * (word (mid w v) i j)^2) = _
  rw [SignLimits.mean_add,SignLimits.mean_add,SignLimits.mean_add,average_constant,
    SignLimits.mean_mul,word_square w i hi,word_square v i hi,word_square _ i hi]
  rfl

theorem stage_joint (g : Frames) (w v : Weight) (i : ℕ) (hi : 0 < i) (s t : ℝ) :
    vol (localFlag g w i s ⊓ localFlag g v i t) =
    SignLimits.mean (fun u => (if s ≤ word w i u then (1:ℝ) else 0) *
      (if t ≤ word v i u then 1 else 0)) := by
  classical
  rw [stage_cut,stage_cut,← stage_inter,stage_vol _ _ hi]
  congr 1
  funext u
  by_cases h : s ≤ word w i u <;> by_cases h' : t ≤ word v i u <;> simp [h,h']

theorem stage_marg (g : Frames) (w : Weight) (i : ℕ) (hi : 0 < i) (n : ℕ) :
    marg vol (localFlag g w i) n = SignLimits.mean (fun x => Q n (word w i x)) := by
  classical
  unfold Q marg
  rw [SignLimits.mean_add,average_constant,SignLimits.mean_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [SignLimits.mean_mul,stage_cut,stage_vol _ _ hi]
  simp

#print axioms stage_bound
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Exterior SevenModel SmallImage SmallImage.RankMetric Filter Topology Finset
noncomputable section

theorem stage_row (g : Frames) (w v : Weight) (i : ℕ) (hi : 0 < i) (s : ℝ) (n : ℕ) :
    row vol (localFlag g w i s) (localFlag g v i) n =
    SignLimits.mean (fun x => (if s ≤ word w i x then (1:ℝ) else 0) * Q n (word v i x)) := by
  classical
  simp only [Q, mul_add, Finset.mul_sum, SignLimits.mean_add, SignLimits.mean_sum, row]
  congr 1
  · rw [stage_cut,stage_vol _ _ hi]
    simp only [Set.mem_setOf_eq]
    simp_rw [mul_comm _ (-(n:ℝ)),SignLimits.mean_mul]
  · refine sum_congr rfl fun j _ => ?_
    rw [stage_joint g w v i hi]
    simp_rw [mul_left_comm _ (1/(n:ℝ)) _,SignLimits.mean_mul]

theorem stage_cross (g : Frames) (w v : Weight) (i : ℕ) (hi : 0 < i) (k n : ℕ) :
    cross vol (localFlag g w i) (localFlag g v i) k n =
    SignLimits.mean (fun x => Q k (word w i x) * Q n (word v i x)) := by
  simp only [cross,stage_row g w v i hi,stage_marg g v i hi]
  have eq (x : Index i) : Q k (word w i x) * Q n (word v i x) =
      -(k:ℝ) * Q n (word v i x) + ∑ j : Fin (2*k*k), 1/(k:ℝ) *
      ((if qCut k j ≤ word w i x then (1:ℝ) else 0) * Q n (word v i x)) := by
    rw [Q,add_mul,sum_mul]
    simp only [mul_assoc]
  simp only [eq,SignLimits.mean_add,SignLimits.mean_mul,SignLimits.mean_sum]

theorem stage_marg_bound (g : Frames) (w : Weight) (i : ℕ) (hi : 0 < i) (n : ℕ) (hn : 0 < n) :
    |marg vol (localFlag g w i) n| ≤ (1 + energy w)/n := by
  rw [stage_marg g w i hi]
  have h : |SignLimits.mean (fun u => Q n (word w i u) - word w i u)| ≤
      SignLimits.mean (fun u => 1/(n:ℝ) + (word w i u)^2/n) := by
    unfold SignLimits.mean
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Index i)) : (0:ℝ) ≤ _)]
    exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun _ _ => Q_error hn _)) (by positivity)
  rw [SignLimits.mean_sub,word_zero,sub_zero,SignLimits.mean_add,average_constant] at h
  have e : SignLimits.mean (fun u => (word w i u)^2/n) = energy w/n := by
    simp_rw [div_eq_inv_mul, SignLimits.mean_mul, word_square w i hi]
  rwa [e,← add_div] at h

variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
abbrev Rk := rank (rankData F hF)
def atStage (X : Family3) (i : ℕ) := fun t => X t i

theorem tend_vol (U : FieldFamily) :
    Tendsto (fun i => vol (U i)) F (𝓝 (Rk F hF U)) := limit_rank (rankData F hF) U

theorem tend_marg (X : Family3) (n : ℕ) :
    Tendsto (fun i => marg vol (atStage X i) n) F (𝓝 (marg (Rk F hF) X n)) :=
  tendsto_const_nhds.add (tendsto_finset_sum _ fun j _ =>
    tendsto_const_nhds.mul (tend_vol F hF (X (qCut n j))))

theorem tend_row (U : FieldFamily) (X : Family3) (n : ℕ) :
    Tendsto (fun i => row vol (U i) (atStage X i) n) F (𝓝 (row (Rk F hF) U X n)) :=
  (tendsto_const_nhds.mul (tend_vol F hF U)).add (tendsto_finset_sum _ fun j _ =>
    tendsto_const_nhds.mul (tend_vol F hF (U ⊓ X (qCut n j))))

theorem tend_cross (P X : Family3) (k n : ℕ) :
    Tendsto (fun i => cross vol (atStage P i) (atStage X i) k n)
      F (𝓝 (cross (Rk F hF) P X k n)) :=
  (tendsto_const_nhds.mul (tend_marg F hF X n)).add (tendsto_finset_sum _ fun j _ =>
    tendsto_const_nhds.mul (tend_row F hF (P (qCut k j)) X n))

theorem row_bound (g : Frames) (w v : Weight) (n : ℕ) (hn : 0 < n) (U : FieldFamily) :
    row (Rk F hF) U (levels g w) n + row (Rk F hF) U (levels g v) n -
    2*row (Rk F hF) U (levels g (mid w v)) n ≤ penalty w v / n := by
  apply le_of_tendsto (((tend_row F hF U (levels g w) n).add (tend_row F hF U (levels g v) n)).sub
    (tendsto_const_nhds.mul (tend_row F hF U (levels g (mid w v)) n)))
  filter_upwards [hF (eventually_gt_atTop 0)] with i hi
  exact stage_bound g w v i n hi hn U

theorem marg_zero (g : Frames) (w : Weight) :
    Tendsto (marg (Rk F hF) (levels g w)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
    (a:=1 + energy w))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs]
  apply le_of_tendsto (tend_marg F hF (levels g w) n).abs
  filter_upwards [hF (eventually_gt_atTop 0)] with i hi
  exact stage_marg_bound g w i hi n hn

#print axioms row_bound
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Filter Topology
noncomputable section
variable {L : Type} [Lattice L]
def EnergyLimit (R : L → ℝ) (P X : ℝ → L) (r : ℝ) :=
  Tendsto (fun p : ℕ × ℕ => cross R P X p.1 p.2) atTop (𝓝 r)
def SqInt (R : L → ℝ) (P : ℝ → L) := ∃ r, EnergyLimit R P P r
def inner (R : L → ℝ) (P X : ℝ → L) :=
  limUnder atTop (fun p : ℕ × ℕ => cross R P X p.1 p.2)
def distSq (R : L → ℝ) (P X : ℝ → L) :=
  inner R P P + inner R X X - 2 * inner R P X
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint

open Filter MeasureTheory
open scoped Topology

noncomputable section
variable {L : Type} [Lattice L]

/-- A joint law with closed upper tails. The ordering of the flags is required
only at the level of the ranks of their pairwise meets. -/
structure Law (R : L → ℝ) (P X : ℝ → L) where
  antiP : ∀ s t, s ≤ t → R (P s ⊓ P t) = R (P t)
  antiX : ∀ s t, s ≤ t → R (X s ⊓ X t) = R (X t)
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  p : Ω → ℝ
  x : Ω → ℝ
  hp : Measurable p
  hx : Measurable x
  hp2 : Integrable (fun u => p u ^ 2) μ
  hx2 : Integrable (fun u => x u ^ 2) μ
  tailP (s : ℝ) : μ.real {u | s ≤ p u} = R (P s)
  tailX (t : ℝ) : μ.real {u | t ≤ x u} = R (X t)
  tailPX (s t : ℝ) : μ.real {u | s ≤ p u ∧ t ≤ x u} = R (P s ⊓ X t)

attribute [instance] Law.space Law.prob

namespace Law
variable {R : L → ℝ} {P X : ℝ → L} (l : Law R P X)

def dot : ℝ := ∫ u, l.p u * l.x u ∂l.μ
def dsq : ℝ := ∫ u, (l.p u - l.x u) ^ 2 ∂l.μ

def flip : Law R X P where
  antiP := l.antiX
  antiX := l.antiP
  Ω := l.Ω
  μ := l.μ
  p := l.x
  x := l.p
  hp := l.hx
  hx := l.hp
  hp2 := l.hx2
  hx2 := l.hp2
  tailP := l.tailX
  tailX := l.tailP
  tailPX s t := by
    rw [inf_comm, ← l.tailPX]
    simp only [and_comm]

def left : Law R P P where
  antiP := l.antiP
  antiX := l.antiP
  Ω := l.Ω
  μ := l.μ
  p := l.p
  x := l.p
  hp := l.hp
  hx := l.hp
  hp2 := l.hp2
  hx2 := l.hp2
  tailP := l.tailP
  tailX := l.tailP
  tailPX s t := by
    rcases le_total s t with h | h
    · rw [l.antiP s t h, ← l.tailP]
      congr 1
      ext u
      exact ⟨fun h' => h'.2, fun h' => ⟨le_trans h h', h'⟩⟩
    · rw [inf_comm, l.antiP t s h, ← l.tailP]
      congr 1
      ext u
      exact ⟨fun h' => h'.1, fun h' => ⟨h', le_trans h h'⟩⟩

def right : Law R X X := l.flip.left

theorem flip_dot : l.flip.dot = l.dot := by
  change (∫ u, l.x u * l.p u ∂l.μ) = ∫ u, l.p u * l.x u ∂l.μ
  simp_rw [mul_comm (l.x _) (l.p _)]

theorem integrable_prod : Integrable (fun u => l.p u * l.x u) l.μ := by
  refine (l.hp2.add'' l.hx2).mono' (l.hp.mul l.hx).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (l.p u + l.x u)],
    by nlinarith [sq_nonneg (l.p u - l.x u)]⟩

theorem dsq_eq : l.dsq = l.left.dot + l.right.dot - 2 * l.dot := by
  change (∫ u, (l.p u - l.x u)^2 ∂l.μ) =
    (∫ u, l.p u * l.p u ∂l.μ) + (∫ u, l.x u * l.x u ∂l.μ) -
      2 * (∫ u, l.p u * l.x u ∂l.μ)
  have he (u : l.Ω) : (l.p u - l.x u)^2 = l.p u ^ 2 + l.x u ^ 2 - 2 * (l.p u * l.x u) := by
    ring
  simp_rw [he]
  rw [integral_sub (l.hp2.add'' l.hx2) (l.integrable_prod.const_mul 2),
    integral_add l.hp2 l.hx2, integral_const_mul]
  simp only [sq]

section Staircase

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p h : Ω → ℝ}

private def cutInd (p : Ω → ℝ) (s : ℝ) (u : Ω) : ℝ := if s ≤ p u then 1 else 0

private theorem measurable_cutInd (hp : Measurable p) (s : ℝ) :
    Measurable (cutInd p s) :=
  Measurable.ite (measurableSet_le measurable_const hp) measurable_const measurable_const

omit [MeasurableSpace Ω] in
private theorem norm_cutInd_le (p : Ω → ℝ) (s : ℝ) (u : Ω) : ‖cutInd p s u‖ ≤ 1 := by
  by_cases h : s ≤ p u <;> simp [cutInd, h]

private theorem integral_cutInd (hp : Measurable p) (s : ℝ) :
    (∫ u, cutInd p s u ∂μ) = μ.real {u | s ≤ p u} := by
  have hm : MeasurableSet {u | s ≤ p u} := measurableSet_le measurable_const hp
  rw [← integral_indicator_one (μ := μ) hm]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by simp [cutInd, Set.indicator]

private theorem integral_staircase_mul (hp : Measurable p) (hh : Integrable h μ) (n : ℕ) :
    (∫ u, Q n (p u) * h u ∂μ) = -(n : ℝ) * (∫ u, h u ∂μ) +
      ∑ i : Fin (2*n*n), (1 / (n : ℝ)) * (∫ u, cutInd p (qCut n i) u * h u ∂μ) := by
  let f (i : Fin (2*n*n)) (u : Ω) := (1 / (n : ℝ)) * (cutInd p (qCut n i) u * h u)
  have hf (i : Fin (2*n*n)) (_ : i ∈ Finset.univ) : Integrable (f i) μ :=
    (hh.bdd_mul (c := 1) (measurable_cutInd hp _).aestronglyMeasurable
      (ae_of_all _ (norm_cutInd_le p _))).const_mul _
  have he (u : Ω) : Q n (p u) * h u = -(n : ℝ) * h u + ∑ i, f i u := by
    simp only [Q, f, cutInd, add_mul, Finset.sum_mul, mul_assoc]
  simp_rw [he]
  rw [integral_add (hh.const_mul _) (integrable_finset_sum _ hf),
    integral_finset_sum _ hf, integral_const_mul]
  simp only [f, integral_const_mul]

end Staircase

theorem marg_eq (n : ℕ) : marg R X n = ∫ u, Q n (l.x u) ∂l.μ := by
  have h := integral_staircase_mul l.hx (integrable_const (μ := l.μ) (1 : ℝ)) n
  simp only [mul_one, integral_const, probReal_univ, one_smul, integral_cutInd l.hx,
    l.tailX] at h
  exact h.symm

private theorem integral_joint (s t : ℝ) :
    (∫ u, cutInd l.x t u * cutInd l.p s u ∂l.μ) = R (P s ⊓ X t) := by
  have hm : MeasurableSet {u | s ≤ l.p u ∧ t ≤ l.x u} :=
    (measurableSet_le measurable_const l.hp).inter (measurableSet_le measurable_const l.hx)
  rw [← l.tailPX, ← integral_indicator_one hm]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  by_cases hp : s ≤ l.p u <;> by_cases hx : t ≤ l.x u <;> simp [cutInd, Set.indicator, hp, hx]

private theorem row_eq (s : ℝ) (n : ℕ) :
    row R (P s) X n = ∫ u, cutInd l.p s u * Q n (l.x u) ∂l.μ := by
  have hi : Integrable (cutInd l.p s) l.μ := Integrable.of_bound
    (measurable_cutInd l.hp s).aestronglyMeasurable 1 (ae_of_all _ (norm_cutInd_le l.p s))
  simp_rw [mul_comm (cutInd l.p s _) (Q n _)]
  rw [integral_staircase_mul l.hx hi, integral_cutInd l.hp, l.tailP]
  simp only [row, l.integral_joint]

theorem cross_eq (k n : ℕ) :
    cross R P X k n = ∫ u, Q k (l.p u) * Q n (l.x u) ∂l.μ := by
  rw [integral_staircase_mul l.hp (integrable_Q l.hx n)]
  simp only [cross, l.marg_eq, l.row_eq]

theorem iterated : ∃ z : ℕ → ℝ, (∀ k, Tendsto (cross R P X k) atTop (𝓝 (z k))) ∧
    Tendsto z atTop (𝓝 l.dot) := by
  refine ⟨fun k => ∫ u, Q k (l.p u) * l.x u ∂l.μ, fun k => ?_,
    tendsto_integral_Q_mul l.hp l.hx l.hp2 l.hx2⟩
  have hQ2 : Integrable (fun u => Q k (l.p u) ^ 2) l.μ := by
    simp only [sq]
    exact integrable_Q_mul l.hp (integrable_Q l.hp k) k
  have h := tendsto_integral_Q_mul l.hx ((measurable_Q k).comp l.hp) l.hx2 hQ2
  simp only [Function.comp_apply] at h
  simp_rw [mul_comm _ (Q k _)] at h
  have he : cross R P X k = fun n => ∫ u, Q k (l.p u) * Q n (l.x u) ∂l.μ :=
    funext (l.cross_eq k)
  rw [he]
  exact h

theorem diagonal : Tendsto (fun n => cross R P X n n) atTop (𝓝 l.dot) := by
  simp_rw [l.cross_eq]
  exact tendsto_integral_Q_mul_Q l.hp l.hx l.hp2 l.hx2

end Law
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint

open Graviterra.SignLimits Finset
noncomputable section

section FourthMoment
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Pairing opposite values of the i-th sign gives the fourth moment correction.
The squared coefficient is unchanged by the flip. -/
private theorem cube_fourth_pair (a : I → ℝ) (i : I) :
    mean (fun w => cube a i w * s (cube a) w ^ 3) =
      3 * (a i)^2 * mean (fun w => s (cube a) w ^ 2) - 2 * (a i)^4 := by
  obtain ⟨e, he⟩ := cube_flip i
  let f (w : I → Bool) := cube a i w * s (cube a) w ^ 3 - 3 * (a i)^2 * (s (cube a) w ^ 2)
  have hf (w : I → Bool) : f (e w) + f w = -(4 * (a i)^4) * 1 := by
    dsimp only [f]
    rw [(he a w).1, (he a w).2]
    have hsq : (a i)^2 = cube a i w ^ 2 := by rw [← sq_abs (cube a i w), cube_abs, sq_abs]
    rw [show (a i)^4 = ((a i)^2)^2 by ring, hsq]
    ring
  have hinv : mean (fun w => f (e w)) = mean f := by
    unfold mean
    rw [e.sum_comp]
  have hp : mean (fun w => f (e w) + f w) = mean (fun _ : I → Bool => -(4 * (a i)^4) * 1) :=
    congrArg mean (funext hf)
  rw [mean_add, hinv, mean_mul, mean_one] at hp
  unfold f at hp
  rw [mean_sub, mean_mul] at hp
  linarith

theorem cube_fourth (a : I → ℝ) :
    mean (fun w => s (cube a) w ^ 4) =
      3 * (mean (fun w => s (cube a) w ^ 2)) ^ 2 - 2 * ∑ i, (a i)^4 := by
  have he (w : I → Bool) : s (cube a) w ^ 4 = ∑ i, cube a i w * s (cube a) w ^ 3 := by
    rw [← Finset.sum_mul]
    change s (cube a) w ^ 4 = s (cube a) w * s (cube a) w ^ 3
    ring
  have hv : mean (fun w => s (cube a) w ^ 2) = ∑ i, (a i)^2 := by
    simpa only [sq] using cube_cov a a
  simp_rw [he]
  rw [mean_sum (fun i w => cube a i w * s (cube a) w ^ 3)]
  simp_rw [cube_fourth_pair, hv]
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
  ring

theorem score_fourth_le (w : I → ℝ) {m : ℕ} (hm : 0 < m) :
    mean (fun x => (score w m x) ^ 4) ≤ 3 * (∑ a, (w a)^2)^2 := by
  have h := cube_fourth (coefficients w m 1)
  have hv : mean (fun x => (score w m x)^2) = ∑ a, (w a)^2 := by
    simpa only [sq] using score_cov w w hm
  simp only [coefficients_score, div_one, hv] at h
  rw [h]
  exact sub_le_self _ (by positivity)

end FourthMoment

theorem score_fourth (w : Fin 3 → ℝ) :
    ∃ C : ℝ, ∀ m : ℕ, 0 < m → mean (fun x => (score w m x)^4) ≤ C :=
  ⟨3 * (∑ a, (w a)^2)^2, fun _ hm => score_fourth_le w hm⟩

end
end Graviterra.Midpoint

namespace Graviterra.Midpoint

open Graviterra.SignLimits Finset
noncomputable section

private def qMajorant (x y : ℝ) := 2 * (1 + x^4) + 2 * (1 + y^4)

private theorem qWeighted {n : ℕ} (hn : 0 < n) (x y b : ℝ) (hb : |b| ≤ |y| + 1) :
    |(Q n x - x) * b| ≤ qMajorant x y / n := by
  have hy : |y| + 1 ≤ 2 * (1 + y^2) := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  rw [abs_mul]
  refine (mul_le_mul (Q_error hn x) (hb.trans hy) (abs_nonneg _) (by positivity)).trans ?_
  rw [← add_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold qMajorant
  nlinarith [sq_nonneg (x^2 - y^2), sq_nonneg (x^2 - 1), sq_nonneg (y^2 - 1)]

private theorem qProduct_error {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (x y : ℝ) :
    |Q i x * Q j y - x * y| ≤ qMajorant x y / i + qMajorant x y / j := by
  have h₁ := qWeighted hi x y (Q j y) (abs_Q_le_add_one j y)
  have h₂ := qWeighted hj y x x (by linarith)
  rw [show qMajorant y x = qMajorant x y by unfold qMajorant; exact add_comm _ _] at h₂
  rw [show Q i x * Q j y - x * y = (Q i x - x) * Q j y + (Q j y - y) * x by ring]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

private theorem qMean_div {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (r : ℝ) :
    mean (fun x => f x / r) = mean f / r := by
  unfold mean
  rw [← Finset.sum_div, div_right_comm]

private theorem qMean_abs {Ω : Type} [Fintype Ω] (f : Ω → ℝ) :
    |mean f| ≤ mean (fun x => |f x|) := by
  unfold mean
  rw [abs_div, abs_of_nonneg (show 0 ≤ (Fintype.card Ω : ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

/-- The two meshes may grow independently of each other and of the row length. -/
theorem score_Q_error_le {I : Type} [Fintype I] [DecidableEq I] (w v : I → ℝ)
    {m i j : ℕ} (hm : 0 < m) (hi : 0 < i) (hj : 0 < j) :
    let C := 2 * (1 + 3 * (∑ a, (w a)^2)^2) + 2 * (1 + 3 * (∑ a, (v a)^2)^2)
    |mean (fun x => Q i (score w m x) * Q j (score v m x)) - (∑ a, w a * v a)| ≤
      C / i + C / j := by
  intro C
  let f (x : I × Fin m → Bool) := qMajorant (score w m x) (score v m x)
  have hf : mean f ≤ C := by
    unfold f qMajorant C
    rw [mean_add, mean_mul, mean_add, mean_one, mean_mul, mean_add, mean_one]
    linarith [score_fourth_le w hm, score_fourth_le v hm]
  rw [← score_cov w v hm, ← mean_sub]
  refine (qMean_abs _).trans ?_
  calc
    _ ≤ mean (fun x => f x / i + f x / j) :=
      mean_le fun x => qProduct_error hi hj (score w m x) (score v m x)
    _ = mean f / i + mean f / j := by rw [mean_add, qMean_div, qMean_div]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hf (by positivity))
      (div_le_div_of_nonneg_right hf (by positivity))

theorem score_Q_error (w v : Fin 3 → ℝ) :
    ∃ C : ℝ, ∀ m i j : ℕ, 0 < m → 0 < i → 0 < j →
      |mean (fun x => Q i (score w m x) * Q j (score v m x)) - (∑ a, w a * v a)| ≤
        C / i + C / j :=
  ⟨2 * (1 + 3 * (∑ a, (w a)^2)^2) + 2 * (1 + 3 * (∑ a, (v a)^2)^2),
    fun _ _ _ hm hi hj => score_Q_error_le w v hm hi hj⟩

end
end Graviterra.Midpoint
namespace Graviterra.Midpoint
noncomputable section
open Finset
variable {L : Type} [Lattice L]

/-- The finite rectangle conditions on the ranks of two decreasing families.
They require no joint measure or continuity assumptions. -/
structure TailPair (R : L → ℝ) (P X : ℝ → L) : Prop where
  antiP : ∀ s t, s ≤ t → R (P s ⊓ P t) = R (P t)
  antiX : ∀ s t, s ≤ t → R (X s ⊓ X t) = R (X t)
  pbound : ∀ s, 0 ≤ R (P s) ∧ R (P s) ≤ 1
  xbound : ∀ t, 0 ≤ R (X t) ∧ R (X t) ≤ 1
  pmono : Antitone (R ∘ P)
  xmono : Antitone (R ∘ X)
  nonneg : ∀ s t, 0 ≤ R (P s ⊓ X t)
  left : ∀ s t, R (P s ⊓ X t) ≤ R (P s)
  right : ∀ s t, R (P s ⊓ X t) ≤ R (X t)
  both : ∀ s t, R (P s) + R (X t) ≤ 1 + R (P s ⊓ X t)
  dx : ∀ s s' t, s ≤ s' →
    0 ≤ R (P s ⊓ X t) - R (P s' ⊓ X t) ∧
    R (P s ⊓ X t) - R (P s' ⊓ X t) ≤ R (P s) - R (P s')
  dy : ∀ s t t', t ≤ t' →
    0 ≤ R (P s ⊓ X t) - R (P s ⊓ X t') ∧
    R (P s ⊓ X t) - R (P s ⊓ X t') ≤ R (X t) - R (X t')
  rect : ∀ s s' t t', s ≤ s' → t ≤ t' →
    0 ≤ R (P s ⊓ X t) - R (P s' ⊓ X t) - R (P s ⊓ X t') + R (P s' ⊓ X t')

namespace TailPair

private abbrev Mean (Ω : Type) := (Ω → ℝ) →ₗ[ℝ] ℝ
private def Positive {Ω : Type} (E : Mean Ω) : Prop :=
  ∀ F, (∀ u, 0 ≤ F u) → 0 ≤ E F

private def bit (s x : ℝ) : ℝ := if s ≤ x then 1 else 0

private lemma bit_below {s a : ℝ} (h : a ≤ s) : bit s (a - 1) = 0 :=
  if_neg (by linarith)

private lemma bit_floor (a x : ℝ) : bit a (max a x) = 1 :=
  if_pos (le_max_left _ _)

private lemma bit_above {s a : ℝ} (h : a < s) (x : ℝ) :
    bit s (max a x) = bit s x := by
  simp [bit, h.not_ge]

/-- On any finite grid an antitone tail table is realized by a positive
functional. The new least cut separates the lower atom from the remaining mass. -/
private theorem finite_tail (g : ℝ → ℝ) (hg : Antitone g) (T : Finset ℝ)
    (m : ℝ) (hm : 0 ≤ m) (hb : ∀ t ∈ T, 0 ≤ g t ∧ g t ≤ m) :
    ∃ E : Mean ℝ, Positive E ∧ E (fun _ => 1) = m ∧ ∀ t ∈ T, E (bit t) = g t := by
  induction T using Finset.induction_on_min generalizing m with
  | h0 =>
    refine ⟨m • (LinearMap.proj (0 : ℝ) : Mean ℝ), ?_, ?_, ?_⟩
    · exact fun F hF => mul_nonneg hm (hF 0)
    · change m * 1 = m
      rw [mul_one]
    · simp
  | step a T ha ih =>
    have ha' := hb a (Finset.mem_insert_self _ _)
    obtain ⟨E, hE, hmE, ht⟩ := ih (g a) ha'.1 (fun t h =>
      ⟨(hb t (Finset.mem_insert_of_mem h)).1, hg (ha t h).le⟩)
    let E' : Mean ℝ := E.comp (LinearMap.funLeft ℝ ℝ (max a)) +
      (m - g a) • (LinearMap.proj (a - 1) : Mean ℝ)
    have eval (F : ℝ → ℝ) : E' F = E (fun x => F (max a x)) + (m - g a) * F (a - 1) := rfl
    refine ⟨E', ?_, ?_, ?_⟩
    · intro F hF
      rw [eval]
      exact add_nonneg (hE _ fun _ => hF _) (mul_nonneg (sub_nonneg.mpr ha'.2) (hF _))
    · rw [eval, hmE, mul_one]
      ring
    · intro t h
      rw [eval]
      rcases Finset.mem_insert.mp h with rfl | ht'
      · simp only [bit_floor, bit_below le_rfl, hmE, mul_zero, add_zero]
      · simp only [bit_above (ha t ht'), bit_below (ha t ht').le, ht t ht', mul_zero, add_zero]

private def realizes (E : Mean (ℝ × ℝ)) (m : ℝ) (f g : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (S T : Finset ℝ) : Prop :=
  Positive E ∧ E (fun _ => 1) = m ∧
    (∀ s ∈ S, E (fun u => bit s u.1) = f s) ∧
    (∀ t ∈ T, E (fun u => bit t u.2) = g t) ∧
    (∀ s ∈ S, ∀ t ∈ T, E (fun u => bit s u.1 * bit t u.2) = H s t)

/-- Split off the strip below the least first-coordinate cut. The rectangle
inequality controls the next strip's second-coordinate tail. -/
private theorem finite_pair {R : L → ℝ} {P X : ℝ → L} (h : TailPair R P X)
    (S T : Finset ℝ) (m : ℝ) (g : ℝ → ℝ) (hm : 0 ≤ m) (hg : Antitone g)
    (hgb : ∀ t, 0 ≤ g t ∧ g t ≤ m)
    (hfb : ∀ s ∈ S, R (P s) ≤ m)
    (hr : ∀ s ∈ S, ∀ t, R (P s ⊓ X t) ≤ g t)
    (hb : ∀ s ∈ S, ∀ t, R (P s) + g t ≤ m + R (P s ⊓ X t))
    (hd : ∀ s ∈ S, ∀ t t', t ≤ t' → R (P s ⊓ X t) - R (P s ⊓ X t') ≤ g t - g t') :
    ∃ E, realizes E m (R ∘ P) g (fun s t => R (P s ⊓ X t)) S T := by
  induction S using Finset.induction_on_min generalizing m g with
  | h0 =>
    obtain ⟨E, hE, hmE, ht⟩ := finite_tail g hg T m hm (fun t _ => hgb t)
    refine ⟨E.comp (LinearMap.funLeft ℝ ℝ (fun x => ((0 : ℝ), x))),
      fun _ hF => hE _ (fun _ => hF _), hmE, by simp, ht, by simp⟩
  | step a S ha ih =>
    have ha' := Finset.mem_insert_self a S
    have aux : Antitone (fun t => g t - R (P a ⊓ X t)) := by
      intro t t' htt
      dsimp
      linarith only [hd a ha' t t' htt]
    obtain ⟨D, hD, hmD, htD⟩ := finite_tail _ aux T (m - R (P a))
      (sub_nonneg.mpr (hfb a ha')) (fun t _ =>
        ⟨sub_nonneg.mpr (hr a ha' t), by linarith only [hb a ha' t]⟩)
    obtain ⟨E, hE, hmE, hsE, htE, hpE⟩ := ih (R (P a)) (fun t => R (P a ⊓ X t))
      (h.pbound a).1 (fun {t t'} htt => sub_nonneg.mp (h.dy a t t' htt).1)
      (fun t => ⟨h.nonneg a t, h.left a t⟩)
      (fun s hs => h.pmono (ha s hs).le)
      (fun s hs t => sub_nonneg.mp (h.dx a s t (ha s hs).le).1)
      (fun s hs t => by linarith only [(h.dx a s t (ha s hs).le).2])
      (fun s hs t t' htt => by linarith only [h.rect a s t t' (ha s hs).le htt])
    let E' : Mean (ℝ × ℝ) :=
      E.comp (LinearMap.funLeft ℝ ℝ (fun u : ℝ × ℝ => (max a u.1, u.2))) +
      D.comp (LinearMap.funLeft ℝ ℝ (fun x => (a - 1, x)))
    have eval (F : ℝ × ℝ → ℝ) :
        E' F = E (fun u => F (max a u.1, u.2)) + D (fun x => F (a - 1, x)) := rfl
    refine ⟨E', ?_, ?_, ?_, ?_, ?_⟩
    · intro F hF
      rw [eval]
      exact add_nonneg (hE _ fun _ => hF _) (hD _ fun _ => hF _)
    · rw [eval, hmE, hmD]
      ring
    · intro s hs
      rw [eval]
      rcases Finset.mem_insert.mp hs with rfl | hs
      · simp only [bit_floor, bit_below le_rfl, hmE, ← Pi.zero_def, map_zero, add_zero,
          Function.comp_apply]
      · simp only [bit_above (ha s hs), bit_below (ha s hs).le, hsE s hs,
          ← Pi.zero_def, map_zero, add_zero]
    · intro t ht
      rw [eval, htE t ht, htD t ht]
      ring
    · intro s hs t ht
      rw [eval]
      rcases Finset.mem_insert.mp hs with rfl | hs
      · simp only [bit_floor, bit_below le_rfl, one_mul, zero_mul, htE t ht,
          ← Pi.zero_def, map_zero, add_zero]
      · simp only [bit_above (ha s hs), bit_below (ha s hs).le, hpE s hs t ht, zero_mul,
          ← Pi.zero_def, map_zero, add_zero]

private theorem mean_Q {Ω : Type} (E : Mean Ω) (p F : Ω → ℝ) (n : ℕ) :
    E (fun u => Q n (p u) * F u) = -(n : ℝ) * E F +
      ∑ i : Fin (2*n*n), (1 / (n : ℝ)) * E (fun u => bit (qCut n i) (p u) * F u) := by
  have he : (fun u => Q n (p u) * F u) = -(n : ℝ) • F +
      ∑ i : Fin (2*n*n), (1 / (n : ℝ)) • (fun u => bit (qCut n i) (p u) * F u) := by
    funext u
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Q, add_mul,
      Finset.sum_mul, mul_assoc, bit]
  simp only [he, map_add, map_sum, map_smul, smul_eq_mul]

private theorem mean_cross {Ω : Type} {R : L → ℝ} {P X : ℝ → L}
    {S T : Finset ℝ} (E : Mean Ω) (p x : Ω → ℝ) (hm : E (fun _ => 1) = 1)
    (hp : ∀ s ∈ S, E (fun u => bit s (p u)) = R (P s))
    (hx : ∀ t ∈ T, E (fun u => bit t (x u)) = R (X t))
    (hpx : ∀ s ∈ S, ∀ t ∈ T, E (fun u => bit s (p u) * bit t (x u)) = R (P s ⊓ X t))
    (i j : ℕ) (hi : ∀ a, qCut i a ∈ S) (hj : ∀ b, qCut j b ∈ T) :
    E (fun u => Q i (p u) * Q j (x u)) = cross R P X i j := by
  have hmarg : E (fun u => Q j (x u)) = marg R X j := by
    have hm' := mean_Q E x (fun _ => 1) j
    simp only [mul_one, hm] at hm'
    rw [hm', marg]
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun b _ =>
      congrArg (_ * ·) (hx _ (hj b))))
  rw [cross, mean_Q E p (fun u => Q j (x u)), hmarg]
  congr 1
  refine Finset.sum_congr rfl fun a _ => congrArg ((1 / (i : ℝ)) * ·) ?_
  have he := mean_Q E x (fun u => bit (qCut i a) (p u)) j
  simp_rw [mul_comm _ (bit (qCut i a) (p _))] at he
  rw [he, row, hp _ (hi a)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun b _ =>
    congrArg (_ * ·) (hpx _ (hi a) _ (hj b))))

private theorem mean_self {Ω : Type} {R : L → ℝ} {P : ℝ → L} {S : Finset ℝ}
    (E : Mean Ω) (p : Ω → ℝ) (hp : ∀ s ∈ S, E (fun u => bit s (p u)) = R (P s))
    (ha : ∀ s t, s ≤ t → R (P s ⊓ P t) = R (P t)) :
    ∀ s ∈ S, ∀ t ∈ S, E (fun u => bit s (p u) * bit t (p u)) = R (P s ⊓ P t) := by
  have hbit (s t x : ℝ) (hst : s ≤ t) : bit s x * bit t x = bit t x := by
    by_cases ht : t ≤ x
    · simp [bit, ht, hst.trans ht]
    · simp [bit, ht]
  intro s hs t ht
  rcases le_total s t with h | h
  · simp only [hbit s t _ h, hp t ht, ha s t h]
  · simp only [inf_comm (P s), mul_comm (bit s _), hbit t s _ h, hp s hs, ha t s h]

private theorem mean_cs {Ω : Type} (E : Mean Ω) (hE : Positive E) (F G : Ω → ℝ) :
    |E (fun u => F u * G u)| ^ 2 ≤ E (fun u => F u * F u) * E (fun u => G u * G u) := by
  have hq (t : ℝ) : 0 ≤ E (fun u => F u * F u) * (t * t) +
      (2 * E (fun u => F u * G u)) * t + E (fun u => G u * G u) := by
    have h := hE (fun u => (t * F u + G u)^2) (fun _ => sq_nonneg _)
    have he : (fun u => (t * F u + G u)^2) =
        (t * t) • (fun u => F u * F u) + (2 * t) • (fun u => F u * G u) +
        (fun u => G u * G u) := by
      funext u
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    linarith only [h]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  rw [sq_abs]
  linarith only [hd]

private theorem mean_diff_cs {Ω : Type} (E : Mean Ω) (hE : Positive E)
    (F G H : Ω → ℝ) :
    |E (fun u => F u * H u) - E (fun u => G u * H u)| ^ 2 ≤
      (E (fun u => F u * F u) + E (fun u => G u * G u) -
        2 * E (fun u => F u * G u)) * E (fun u => H u * H u) := by
  have hd := mean_cs E hE (F - G) H
  have he : (fun u => (F - G) u * (F - G) u) =
      (fun u => F u * F u) + (fun u => G u * G u) - (2 : ℝ) • (fun u => F u * G u) := by
    funext u
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have he' : (fun u => (F - G) u * H u) = (fun u => F u * H u) - (fun u => G u * H u) := by
    funext u
    simp only [Pi.sub_apply, sub_mul]
  rw [he, he', map_sub, map_sub, map_add, map_smul, smul_eq_mul] at hd
  exact hd

private def cuts (n : ℕ) := Finset.univ.image (qCut n)
private lemma cut_mem (n : ℕ) (i : Fin (2*n*n)) : qCut n i ∈ cuts n :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Both first-coordinate grids share a single finite realization with the
second-coordinate grid, so Cauchy–Schwarz applies to the difference. -/
theorem cross_cs {R : L → ℝ} {P X : ℝ → L} (h : TailPair R P X) (i j k : ℕ) :
    |cross R P X i k - cross R P X j k| ^ 2 ≤
      (cross R P P i i + cross R P P j j - 2 * cross R P P i j) * cross R X X k k := by
  obtain ⟨E, hE, hm, hp, hx, hpx⟩ := finite_pair h (cuts i ∪ cuts j) (cuts k) 1 (R ∘ X)
    zero_le_one h.xmono h.xbound (fun s _ => (h.pbound s).2)
    (fun s _ => h.right s) (fun s _ => h.both s)
    (fun s _ t t' htt => (h.dy s t t' htt).2)
  have hi : ∀ a, qCut i a ∈ cuts i ∪ cuts j := fun a => Finset.mem_union_left _ (cut_mem i a)
  have hj : ∀ a, qCut j a ∈ cuts i ∪ cuts j := fun a => Finset.mem_union_right _ (cut_mem j a)
  simp only [Function.comp_apply] at hp hx
  have pp := mean_self E Prod.fst hp h.antiP
  have xx := mean_self E Prod.snd hx h.antiX
  have cs := mean_diff_cs E hE (fun u => Q i u.1) (fun u => Q j u.1) (fun u => Q k u.2)
  rw [mean_cross E Prod.fst Prod.snd hm hp hx hpx i k hi (cut_mem k),
    mean_cross E Prod.fst Prod.snd hm hp hx hpx j k hj (cut_mem k),
    mean_cross E Prod.fst Prod.fst hm hp hp pp i i hi hi,
    mean_cross E Prod.fst Prod.fst hm hp hp pp j j hj hj,
    mean_cross E Prod.fst Prod.fst hm hp hp pp i j hi hj,
    mean_cross E Prod.snd Prod.snd hm hx hx xx k k (cut_mem k) (cut_mem k)] at cs
  exact cs
end TailPair
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Filter Topology Finset
noncomputable section
variable {L : Type} [Lattice L] {R : L → ℝ} {P X : ℝ → L}

theorem EnergyLimit.value {a : ℝ} (h : EnergyLimit R P X a) : inner R P X = a :=
  Tendsto.limUnder_eq h

theorem cross_swap (R : L → ℝ) (P X : ℝ → L) (k n : ℕ) :
    cross R P X k n = cross R X P n k := by
  simp only [cross,row,marg,mul_add,mul_sum,sum_add_distrib]
  have e : (∑ i : Fin (2*k*k), ∑ j : Fin (2*n*n), (1/(k:ℝ)) *
          (1/(n:ℝ) * R (P (qCut k i) ⊓ X (qCut n j)))) =
      ∑ j : Fin (2*n*n), ∑ i : Fin (2*k*k), 1/(n:ℝ) *
          (1/(k:ℝ) * R (X (qCut n j) ⊓ P (qCut k i))) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [inf_comm, mul_left_comm]
  rw [e]
  simp_rw [mul_left_comm _ (-(k:ℝ)), mul_left_comm _ (-(n:ℝ))]
  ring

theorem fst_top {A B : Type} [Preorder A] [Preorder B] :
    Tendsto (@Prod.fst A B) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst

theorem snd_top {A B : Type} [Preorder A] [Preorder B] :
    Tendsto (@Prod.snd A B) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd

set_option maxHeartbeats 800000 in
theorem EnergyLimit.along {a : ℝ} (h : EnergyLimit R P X a)
    {A : Type} [Preorder A] {i j : A → ℕ}
    (hi : Tendsto i atTop atTop) (hj : Tendsto j atTop atTop) :
    Tendsto (fun p => cross R P X (i p) (j p)) atTop (𝓝 a) := by
  have e : Tendsto (fun p => (i p,j p)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact hi.prodMk hj
  unfold EnergyLimit at h
  exact h.comp e

theorem TailPair.small (h : TailPair R P X) {a b : ℝ}
    (hp : EnergyLimit R P P a) (hx : EnergyLimit R X X b)
    {A : Type} [Preorder A] {i j k : A → ℕ} (hi : Tendsto i atTop atTop)
    (hj : Tendsto j atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun p => dist (cross R P X (i p) (k p)) (cross R P X (j p) (k p))) atTop (𝓝 0) := by
  have lim := ((((hp.along hi hi).add (hp.along hj hj)).sub
    ((tendsto_const_nhds (x:=(2:ℝ))).mul (hp.along hi hj))).mul (hx.along hk hk)).sqrt
  rw [show (a+a-2*a)*b = 0 by ring,Real.sqrt_zero] at lim
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) lim
  rw [Real.dist_eq]
  exact Real.le_sqrt_of_sq_le (h.cross_cs _ _ _)

/-- Cauchy on the product filter. Each staircase can refine at its own rate. -/
theorem mixed_limit (h : TailPair R P X) (h' : TailPair R X P)
    (hp : SqInt R P) (hx : SqInt R X) : EnergyLimit R P X (inner R P X) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hx
  let f := fun p : ℕ × ℕ => cross R P X p.1 p.2
  have c : CauchySeq f := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have a1 : Tendsto (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) atTop atTop := fst_top.comp fst_top
    have a2 : Tendsto (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) atTop atTop := snd_top.comp fst_top
    have b1 : Tendsto (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) atTop atTop := fst_top.comp snd_top
    have b2 : Tendsto (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) atTop atTop := snd_top.comp snd_top
    have lim := (h.small ha hb a1 b1 a2).add (h'.small hb ha a2 b2 b1)
    rw [zero_add] at lim
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) lim
    simp only [cross_swap R X P]
    exact dist_triangle _ _ _
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete c
  unfold EnergyLimit inner
  rw [show limUnder atTop f = r from hr.limUnder_eq]
  exact hr

#print axioms mixed_limit
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint

open Filter MeasureTheory
open scoped Topology

noncomputable section
variable {L : Type} [Lattice L] {R : L → ℝ} {P X : ℝ → L}

namespace Law
variable (l : Law R P X)

/-- Both mesh indices tend to infinity independently. -/
theorem full : EnergyLimit R P X l.dot := by
  unfold EnergyLimit dot
  simp_rw [l.cross_eq]
  rw [← prod_atTop_atTop_eq]
  apply tendsto_integral_filter_of_dominated_convergence (fun u => l.p u ^ 2 + l.x u ^ 2 + 2)
  · exact Eventually.of_forall fun ij => (((measurable_Q ij.1).comp l.hp).mul
      ((measurable_Q ij.2).comp l.hx)).aestronglyMeasurable
  · exact Eventually.of_forall fun ij => ae_of_all _ fun u =>
      qProduct_bound (abs_Q_le_add_one ij.1 (l.p u)) (abs_Q_le_add_one ij.2 (l.x u))
  · exact (l.hp2.add l.hx2).add (integrable_const _)
  · exact ae_of_all _ fun u => ((tendsto_Q (l.p u)).comp tendsto_fst).mul
      ((tendsto_Q (l.x u)).comp tendsto_snd)

include l in
theorem sqInt : SqInt R P := ⟨l.left.dot, l.left.full⟩

theorem inner_eq : inner R P X = l.dot :=
  Filter.Tendsto.limUnder_eq l.full

theorem metric : distSq R P X = l.dsq := by
  rw [distSq, l.left.inner_eq, l.right.inner_eq, l.inner_eq, l.dsq_eq]

/-- One real-valued random variable suffices to establish a square-integrable
flag. The self-meet condition concerns the ranks only. -/
def ofMarginal {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Ω → ℝ} (antiP : ∀ s t, s ≤ t → R (P s ⊓ P t) = R (P t))
    (hp : Measurable p) (hp2 : Integrable (fun u => p u ^ 2) μ)
    (tailP : ∀ s, μ.real {u | s ≤ p u} = R (P s)) : Law R P P where
  antiP := antiP
  antiX := antiP
  Ω := Ω
  μ := μ
  p := p
  x := p
  hp := hp
  hx := hp
  hp2 := hp2
  hx2 := hp2
  tailP := tailP
  tailX := tailP
  tailPX s t := by
    simp_rw [← max_le_iff]
    rw [tailP]
    rcases le_total s t with h | h
    · rw [max_eq_right h, antiP s t h]
    · rw [max_eq_left h, inf_comm, antiP t s h]

end Law

theorem sqInt_of_marginal {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Ω → ℝ} (antiP : ∀ s t, s ≤ t → R (P s ⊓ P t) = R (P t))
    (hp : Measurable p) (hp2 : Integrable (fun u => p u ^ 2) μ)
    (tailP : ∀ s, μ.real {u | s ≤ p u} = R (P s)) :
    SqInt R P ∧ inner R P P = ∫ u, p u ^ 2 ∂μ := by
  let l := Law.ofMarginal antiP hp hp2 tailP
  refine ⟨l.sqInt, l.inner_eq.trans ?_⟩
  change (∫ u, p u * p u ∂μ) = ∫ u, p u ^ 2 ∂μ
  simp only [sq]

end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Exterior SevenModel SmallImage SmallImage.RankMetric Filter

/-- The cuts are nested as realized groups. No simultaneous pointwise
choice of nested finite-stage representatives is needed. -/
def Nested (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop) (P : Family3) : Prop :=
  Antitone (fun t => group (rankData F hF) (P t))

variable {F : Ultrafilter ℕ} {hF : (F : Filter ℕ) ≤ atTop}

theorem nested_levels (g : Frames) (w : Weight) : Nested F hF (levels g w) :=
  fun _ _ h => model_antitone F hF g w h

private theorem nested_bounds (U : FieldFamily) :
    0 ≤ Rk F hF U ∧ Rk F hF U ≤ 1 := by
  have hb := dimension_bounds (point (rankData F hF) U)
  rw [dim_point] at hb
  exact ⟨hb.1, by simpa [rankData] using hb.2⟩

private theorem nested_meet (D : Data Pool (Regular Frames)) {U V : FieldFamily}
    (h : group D V ≤ group D U) : rank D (U ⊓ V) = rank D V := by
  rw [inf_comm]
  exact (sub_eq_zero.mp ((loss_zero D V U).mpr h)).symm

private theorem nested_strip (D : Data Pool (Regular Frames)) {U V : FieldFamily}
    (h : group D V ≤ group D U) (W : FieldFamily) :
    0 ≤ rank D (U ⊓ W) - rank D (V ⊓ W) ∧
      rank D (U ⊓ W) - rank D (V ⊓ W) ≤ rank D U - rank D V := by
  constructor
  · apply sub_nonneg.mpr
    apply rank_le D
    rw [inter_group, inter_group]
    exact inf_le_inf h le_rfl
  · have hj : rank D (V ⊔ W) ≤ rank D (U ⊔ W) := by
      apply rank_le D
      rw [union_group, union_group]
      exact sup_le_sup h le_rfl
    linarith only [modular D U W, modular D V W, hj]

/-- The join of the two off-diagonal meets lies inside the largest meet,
while their intersection lies inside the smallest. Modularity gives the
nonnegative rectangle mass. -/
private theorem nested_rectangle (D : Data Pool (Regular Frames)) {U V W Z : FieldFamily}
    (h : group D V ≤ group D U) (k : group D Z ≤ group D W) :
    0 ≤ rank D (U ⊓ W) - rank D (V ⊓ W) - rank D (U ⊓ Z) + rank D (V ⊓ Z) := by
  have hj : rank D ((V ⊓ W) ⊔ (U ⊓ Z)) ≤ rank D (U ⊓ W) := by
    apply rank_le D
    simp only [union_group, inter_group]
    exact sup_le (inf_le_inf h le_rfl) (inf_le_inf le_rfl k)
  have hm : rank D ((V ⊓ W) ⊓ (U ⊓ Z)) ≤ rank D (V ⊓ Z) :=
    rank_le D (group_mono D (inf_le_inf inf_le_left inf_le_right))
  linarith only [modular D (V ⊓ W) (U ⊓ Z), hj, hm]

/-- Every two nested families in the model obey the finite tail inequalities. -/
theorem nested_pair {P X : Family3} (hp : Nested F hF P) (hx : Nested F hF X) :
    TailPair (Rk F hF) P X where
  antiP _ _ h := nested_meet _ (hp h)
  antiX _ _ h := nested_meet _ (hx h)
  pbound _ := nested_bounds _
  xbound _ := nested_bounds _
  pmono := fun _ _ h => rank_le _ (hp h)
  xmono := fun _ _ h => rank_le _ (hx h)
  nonneg _ _ := (nested_bounds _).1
  left _ _ := rank_le _ (group_mono _ inf_le_left)
  right _ _ := rank_le _ (group_mono _ inf_le_right)
  both s t := by
    rw [Rk, ← modular]
    exact add_le_add (nested_bounds _).2 le_rfl
  dx _ _ t h := nested_strip _ (hp h) (X t)
  dy s t t' h := by
    rw [inf_comm (P s) (X t), inf_comm (P s) (X t')]
    exact nested_strip _ (hx h) (P s)
  rect _ _ _ _ h k := nested_rectangle _ (hp h) (hx k)

end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Exterior SevenModel SmallImage SmallImage.RankMetric Filter Topology Finset
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

/-- The estimate holds before taking the rank limit, uniformly in the stage. -/
theorem model_energy (g : Frames) (w v : Weight) :
    EnergyLimit (Rk F hF) (levels g w) (levels g v) (∑ a, w a * v a) := by
  obtain ⟨C,hC⟩ := score_Q_error w v
  have l : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun p : ℕ × ℕ => C / p.1 + C / p.2) atTop (𝓝 0) := by
    simpa only [zero_add] using (l.comp (fst_top (B:=ℕ))).add (l.comp (snd_top (A:=ℕ)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [eventually_ge_atTop ((1,1) : ℕ × ℕ)] with p hp
  rw [Real.norm_eq_abs]
  apply le_of_tendsto (((tend_cross F hF (levels g w) (levels g v) p.1 p.2).sub
    (tendsto_const_nhds (x:= ∑ a, w a * v a))).abs)
  filter_upwards [hF (eventually_gt_atTop 0)] with i hi
  change |cross vol (localFlag g w i) (localFlag g v i) p.1 p.2 - _| ≤ _
  rw [stage_cross g w v i hi]
  have e := SignLimits.mean_equiv (axes (2*i^4)) (fun x =>
    Q p.1 (SignLimits.score w _ x) * Q p.2 (SignLimits.score v _ x))
  unfold word
  rw [e]
  exact hC _ _ _ (by positivity) hp.1 hp.2

theorem model_sqInt (g : Frames) (w : Weight) :
    SqInt (Rk F hF) (levels g w) := ⟨_,model_energy F hF g w w⟩

theorem mid_norm (g : Frames) (w v : Weight) :
    inner (Rk F hF) (levels g (mid w v)) (levels g (mid w v)) =
      (inner (Rk F hF) (levels g w) (levels g w) +
       inner (Rk F hF) (levels g v) (levels g v))/2 -
        distSq (Rk F hF) (levels g w) (levels g v)/4 := by
  simp only [distSq, (model_energy F hF g _ _).value, mid, Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

#print axioms model_energy
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Exterior SevenModel SmallImage SmallImage.RankMetric Filter Topology Finset
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

/-- A bound which vanishes at every fixed first index suffices once
joint convergence has been proved. -/
theorem fixed_grid {f : ℕ × ℕ → ℝ} {r : ℝ} (hr : Tendsto f atTop (𝓝 r))
    (hb : ∀ k : ℕ, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ n : ℕ, 0 < n → f (k,n) ≤ b n) : r ≤ 0 := by
  by_contra! h
  obtain ⟨⟨k,m⟩, hm⟩ := eventually_atTop.1
    (hr.eventually (lt_mem_nhds (half_lt_self h)))
  obtain ⟨b,lim,hb'⟩ := hb k
  apply (half_pos h).not_ge
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with n hn hn'
  exact le_trans (le_of_lt (hm (k,n) ⟨le_rfl,hn⟩)) (hb' _ hn')

theorem mixed_model {P : Family3} (hp : Nested F hF P) (h2 : SqInt (Rk F hF) P)
    (g : Frames) (w : Weight) :
    EnergyLimit (Rk F hF) P (levels g w) (inner (Rk F hF) P (levels g w)) :=
  mixed_limit (nested_pair hp (nested_levels _ _)) (nested_pair (nested_levels _ _) hp)
    h2 (model_sqInt F hF g w)

/-- A test may mix all frame directions and all summands. -/
theorem inner_concave {P : Family3} (hp : Nested F hF P) (h2 : SqInt (Rk F hF) P)
    (g : Frames) (w v : Weight) :
    inner (Rk F hF) P (levels g w) + inner (Rk F hF) P (levels g v) -
      2 * inner (Rk F hF) P (levels g (mid w v)) ≤ 0 := by
  have l (a : Weight) := mixed_model F hF hp h2 g a
  unfold EnergyLimit at l
  apply fixed_grid (((l w).add (l v)).sub
    ((tendsto_const_nhds (x:=(2:ℝ))).mul (l (mid w v))))
  intro k
  let R := Rk F hF
  let b := fun n : ℕ => -(k:ℝ) * (marg R (levels g w) n + marg R (levels g v) n -
    2*marg R (levels g (mid w v)) n) +
      ∑ _j : Fin (2*k*k), 1/(k:ℝ) * (penalty w v / n)
  refine ⟨b,?_,?_⟩
  · have lm := marg_zero F hF g
    have lt : Tendsto (fun n : ℕ => penalty w v / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have lim := ((tendsto_const_nhds (x:=-(k:ℝ))).mul (((lm w).add (lm v)).sub
      ((tendsto_const_nhds (x:=(2:ℝ))).mul (lm (mid w v))))).add
        (tendsto_finset_sum (univ : Finset (Fin (2*k*k))) fun _ _ =>
          (tendsto_const_nhds (x:=1/(k:ℝ))).mul lt)
    simpa only [add_zero,sub_zero,mul_zero,sum_const_zero] using lim
  · intro n hn
    have hc := sum_le_sum (s:=univ) (fun (j : Fin (2*k*k)) _ =>
      mul_le_mul_of_nonneg_left (row_bound F hF g w v n hn (P (qCut k j)))
        (show 0 ≤ 1/(k:ℝ) by positivity))
    simp only [mul_sub,mul_add,mul_left_comm _ (2:ℝ),sum_add_distrib,sum_sub_distrib,
      ← mul_sum] at hc
    dsimp only [b, R, cross]
    simp only [← mul_sum]
    linarith

#print axioms inner_concave
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Filter Topology Finset
noncomputable section

theorem Q_mono (n : ℕ) : Monotone (Q n) := by
  intro a b hab
  unfold Q
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
    (by positivity))
  by_cases ha : qCut n i ≤ a
  · simp [ha, ha.trans hab]
  · by_cases hb : qCut n i ≤ b <;> simp [ha, hb]

namespace TailPair
variable {L : Type} [Lattice L] {R : L → ℝ} {P X : ℝ → L}

private theorem point_gap {s t : ℝ} (hst : t ≤ s) (x y : ℝ) (n : ℕ) :
    (Q n s - Q n t)^2 * (bit s x - bit s x * bit t y) ≤ (Q n x - Q n y)^2 := by
  by_cases hx : s ≤ x
  · by_cases hy : t ≤ y
    · simpa [bit, hx, hy] using sq_nonneg (Q n x - Q n y)
    · simp only [bit, if_pos hx, if_neg hy, mul_zero, sub_zero, mul_one]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (Q_mono n hst))
        (sub_le_sub (Q_mono n hx) (Q_mono n (le_of_not_ge hy))) 2
  · simpa [bit, hx] using sq_nonneg (Q n x - Q n y)

/-- Inserting two additional cuts into the finite grids records the mass
of the event that the first coordinate reaches s and the second lies below t. -/
theorem finite_gap (h : TailPair R P X) {s t : ℝ} (hst : t ≤ s) (n : ℕ) :
    (Q n s - Q n t)^2 * (R (P s) - R (P s ⊓ X t)) ≤
      cross R P P n n + cross R X X n n - 2 * cross R P X n n := by
  obtain ⟨E, hE, hm, hp, hx, hpx⟩ := finite_pair h (insert s (cuts n)) (insert t (cuts n))
    1 (R ∘ X) zero_le_one h.xmono h.xbound (fun a _ => (h.pbound a).2)
    (fun a _ => h.right a) (fun a _ => h.both a)
    (fun a _ b b' hbb => (h.dy a b b' hbb).2)
  have hi : ∀ i, qCut n i ∈ insert s (cuts n) := fun i => mem_insert_of_mem (cut_mem n i)
  have hj : ∀ i, qCut n i ∈ insert t (cuts n) := fun i => mem_insert_of_mem (cut_mem n i)
  simp only [Function.comp_apply] at hp hx
  have pp := mean_self E Prod.fst hp h.antiP
  have xx := mean_self E Prod.snd hx h.antiX
  have hpos := hE (((fun u => Q n u.1 * Q n u.1) + (fun u => Q n u.2 * Q n u.2) -
        (2 : ℝ) • (fun u => Q n u.1 * Q n u.2)) -
      (Q n s - Q n t)^2 • ((fun u => bit s u.1) - (fun u => bit s u.1 * bit t u.2)))
    (fun u => by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact sub_nonneg.mpr ((point_gap hst u.1 u.2 n).trans (le_of_eq (by ring))))
  rw [map_sub, map_sub, map_add, map_smul, map_smul, map_sub, smul_eq_mul, smul_eq_mul,
    hp s (mem_insert_self _ _), hpx s (mem_insert_self _ _) t (mem_insert_self _ _),
    mean_cross E Prod.fst Prod.fst hm hp hp pp n n hi hi,
    mean_cross E Prod.snd Prod.snd hm hx hx xx n n hj hj,
    mean_cross E Prod.fst Prod.snd hm hp hx hpx n n hi hj] at hpos
  exact sub_nonneg.mp hpos

/-- A gap between two thresholds costs at least its square times the rank
lost by taking the corresponding meet. -/
theorem distSq_lower (h : TailPair R P X) (h' : TailPair R X P)
    (hp : SqInt R P) (hx : SqInt R X) {s t : ℝ} (hst : t ≤ s) :
    (s - t)^2 * (R (P s) - R (P s ⊓ X t)) ≤ distSq R P X := by
  have hm := mixed_limit h h' hp hx
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hx
  rw [distSq, ha.value, hb.value]
  exact le_of_tendsto_of_tendsto'
    ((((tendsto_Q s).sub (tendsto_Q t)).pow 2).mul tendsto_const_nhds)
    (((ha.along tendsto_id tendsto_id).add (hb.along tendsto_id tendsto_id)).sub
      (tendsto_const_nhds.mul (hm.along tendsto_id tendsto_id))) (h.finite_gap hst)

theorem distSq_nonneg (h : TailPair R P X) (h' : TailPair R X P)
    (hp : SqInt R P) (hx : SqInt R X) : 0 ≤ distSq R P X := by
  simpa using h.distSq_lower h' hp hx (le_refl (0 : ℝ))

theorem meet_of_distSq_eq_zero (h : TailPair R P X) (h' : TailPair R X P)
    (hp : SqInt R P) (hx : SqInt R X) (hd : distSq R P X = 0)
    {s t : ℝ} (hst : t < s) : R (P s ⊓ X t) = R (P s) := by
  have hle := h.distSq_lower h' hp hx hst.le
  rw [hd] at hle
  refine le_antisymm (h.left s t) (le_of_not_gt fun he => ?_)
  exact (mul_pos (sq_pos_of_pos (sub_pos.mpr hst)) (sub_pos.mpr he)).not_ge hle

end TailPair
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Exterior SevenModel SmallImage SmallImage.RankMetric Filter Topology Finset
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

def Same (P X : Family3) := ∀ t, group (rankData F hF) (P t) = group (rankData F hF) (X t)

theorem inner_congr {P X P' X' : Family3}
    (h : Same F hF P P') (e : Same F hF X X') :
    inner (Rk F hF) P X = inner (Rk F hF) P' X' := by
  let D := rankData F hF
  have eq {A B : FieldFamily} (u : group D A = group D B) : Rk F hF A = Rk F hF B :=
    le_antisymm (rank_le D u.le) (rank_le D u.ge)
  have r (s t : ℝ) : Rk F hF (P s ⊓ X t) = Rk F hF (P' s ⊓ X' t) := by
    apply eq
    rw [inter_group,inter_group]
    exact congrArg₂ (· ⊓ ·) (h s) (e t)
  simp only [inner, cross, row, marg, r, fun t => eq (h t), fun t => eq (e t)]

theorem dist_congr {P X P' X' : Family3}
    (h : Same F hF P P') (e : Same F hF X X') :
    distSq (Rk F hF) P X = distSq (Rk F hF) P' X' := by
  rw [distSq, distSq, inner_congr F hF h h, inner_congr F hF e e, inner_congr F hF h e]

theorem twice (g : Frames) (w v : Weight) (t : ℝ) :
    levels g (mid w v) (t/2) = levels g (w + v) t := by
  rw [level_mask,level_mask]
  congr 1
  funext i u
  apply propext
  change t/2 ≤ word (mid w v) i u ↔ t ≤ word (w + v) i u
  have e : word (w+v) i u = word w i u + word v i u := add_scores _ _ _ _
  constructor <;> intro h <;> linarith [word_mid w v i u]

def IsMidpoint (X Y M : Family3) : Prop :=
  ∀ P : Family3, Nested F hF P → SqInt (Rk F hF) P →
    distSq (Rk F hF) P M ≤
      (distSq (Rk F hF) P X + distSq (Rk F hF) P Y)/2 - distSq (Rk F hF) X Y/4

theorem frame_midpoint (g : Frames) (w v : Weight) :
    IsMidpoint F hF (levels g w) (levels g v) (levels g (mid w v)) := by
  intro P hp h2
  have h := mid_norm F hF g w v
  unfold distSq at h ⊢
  linarith only [h,inner_concave F hF hp h2 g w v]


/-- The metric midpoint and continuous rectangle sum use the same frame
and the same weights, even when the input frames differ. -/
theorem model_midpoint (g k : Frames) (w v : Weight) :
    ∃ (u : Frames) (σ : Equiv.Perm (Fin 3)),
      upperSpan w u.val = upperSpan w g.val ∧
      upperSpan (v ∘ σ) u.val = upperSpan v k.val ∧
      IsMidpoint F hF (levels g w) (levels k v) (levels u (mid w (v ∘ σ))) ∧
      ∀ (t : ℝ) (V : FieldFamily),
        group (rankData F hF) V ≤ group (rankData F hF) (levels u (mid w (v ∘ σ)) (t/2)) ↔
          gridBelow F hF (levels g w) (levels k v) t V := by
  obtain ⟨u,σ,he,he',hg⟩ := model_sum F hF g k w v
  refine ⟨u,σ,he,he',?_,?_⟩
  · have ex : Same F hF (levels g w) (levels u w) := by
      intro t
      rw [group_levels,group_levels,model_congr F hF u g w w t he]
    have ey : Same F hF (levels k v) (levels u (v ∘ σ)) := by
      intro t
      rw [group_levels,group_levels,model_congr F hF u k (v ∘ σ) v t he']
    intro P hp h2
    have ep : Same F hF P P := fun _ => rfl
    rw [dist_congr F hF ep ex,dist_congr F hF ep ey,dist_congr F hF ex ey]
    exact frame_midpoint F hF u _ _ P hp h2
  · intro t V
    rw [twice,group_levels]
    exact hg t V

#print axioms model_midpoint
#print axioms Law.metric
#print axioms sqInt_of_marginal
#print axioms TailPair.distSq_lower
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Exterior SevenModel SmallImage SmallImage.RankMetric Filter Topology Finset
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

/-- Rank continuity from the left selects the closed upper-cut convention. -/
def ClosedCuts (X : Family3) : Prop := ∀ t : ℝ,
  Tendsto (fun d : ℝ => Rk F hF (X (t-d))) (𝓝[>] 0) (𝓝 (Rk F hF (X t)))

structure Admissible (X : Family3) : Prop where
  nested : Nested F hF X
  finite : SqInt (Rk F hF) X
  closed : ClosedCuts F hF X

theorem model_admissible (g : Frames) (w : Weight) : Admissible F hF (levels g w) :=
  ⟨nested_levels g w,model_sqInt F hF g w,level_left F hF g w⟩

theorem dist_comm {X Y : Family3} (hx : Admissible F hF X) (hy : Admissible F hF Y) :
    distSq (Rk F hF) X Y = distSq (Rk F hF) Y X := by
  have h := nested_pair hx.nested hy.nested
  have h' := nested_pair hy.nested hx.nested
  have lim := (mixed_limit h h' hx.finite hy.finite).along tendsto_id tendsto_id
  have lim' := (mixed_limit h' h hy.finite hx.finite).along tendsto_id tendsto_id
  simp only [cross_swap (Rk F hF) Y X] at lim'
  rw [distSq,distSq,tendsto_nhds_unique lim lim']
  ring

theorem zero_inclusion {X Y : Family3} (hx : Admissible F hF X) (hy : Admissible F hF Y)
    (h : distSq (Rk F hF) X Y = 0) (t : ℝ) :
    group (rankData F hF) (X t) ≤ group (rankData F hF) (Y t) := by
  let R := Rk F hF
  have p := nested_pair hx.nested hy.nested
  have q := nested_pair hy.nested hx.nested
  have l : Tendsto (fun d : ℝ => R (Y (t-d)) - R (Y t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [R,sub_self] using (hy.closed t).sub (tendsto_const_nhds (x:=R (Y t)))
  apply (loss_zero (rankData F hF) _ _).mp
  change R (X t) - R (X t ⊓ Y t) = 0
  refine le_antisymm (ge_of_tendsto l ?_) (sub_nonneg.mpr (p.left _ _))
  filter_upwards [self_mem_nhdsWithin] with d hd
  have lt : t-d < t := sub_lt_self _ (show 0 < d from hd)
  have hh := (p.dy t (t-d) t lt.le).2
  rw [p.meet_of_distSq_eq_zero q hx.finite hy.finite h lt] at hh
  exact hh

theorem zero_iff {X Y : Family3} (hx : Admissible F hF X) (hy : Admissible F hF Y) :
    distSq (Rk F hF) X Y = 0 ↔ Same F hF X Y := by
  constructor
  · intro h t
    exact le_antisymm (zero_inclusion F hF hx hy h t)
      (zero_inclusion F hF hy hx ((dist_comm F hF hy hx).trans h) t)
  · intro h
    rw [dist_congr F hF h (show Same F hF Y Y from fun _ => rfl),distSq]
    ring


/-- Two admissible solutions agree even at atoms, as actual subspaces.
No common frame for the solutions is assumed. -/
theorem midpoint_unique {X Y A B : Family3} (hx : Admissible F hF X) (hy : Admissible F hF Y)
    (ha : Admissible F hF A) (hb : Admissible F hF B)
    (a : IsMidpoint F hF X Y A) (b : IsMidpoint F hF X Y B) : Same F hF A B := by
  apply (zero_iff F hF ha hb).mp
  refine le_antisymm ?_ ((nested_pair ha.nested hb.nested).distSq_nonneg
    (nested_pair hb.nested ha.nested) ha.finite hb.finite)
  have e (Z : Family3) : distSq (Rk F hF) Z Z = 0 := by unfold distSq; ring
  have ax := a X hx.nested hx.finite
  have ay := a Y hy.nested hy.finite
  have ba := b A ha.nested ha.finite
  rw [e] at ax
  rw [e,dist_comm F hF hy hx] at ay
  rw [dist_comm F hF ha hx,dist_comm F hF ha hy] at ba
  linarith only [ax,ay,ba]

theorem unique_model_midpoint (g k : Frames) (w v : Weight) :
    ∃ M : Family3, Admissible F hF M ∧ IsMidpoint F hF (levels g w) (levels k v) M ∧
      (∀ N, Admissible F hF N → IsMidpoint F hF (levels g w) (levels k v) N → Same F hF M N) ∧
      ∀ (t : ℝ) (V : FieldFamily),
        group (rankData F hF) V ≤ group (rankData F hF) (M (t/2)) ↔
          gridBelow F hF (levels g w) (levels k v) t V := by
  obtain ⟨u,σ,_,_,hm,hg⟩ := model_midpoint F hF g k w v
  have ha := model_admissible F hF u (mid w (v ∘ σ))
  exact ⟨_, ha, hm, fun _ hn hn' => midpoint_unique F hF (model_admissible F hF g w)
    (model_admissible F hF k v) ha hn hm hn', hg⟩

#print axioms zero_iff
#print axioms midpoint_unique
#print axioms unique_model_midpoint
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint.TailPair
open Set
noncomputable section
variable {L : Type} [Lattice L] {R : L → ℝ} {P X : ℝ → L}
abbrev Plane := ℝ × ℝ
def east (s : ℝ) : Set Plane := {z | s ≤ z.1}
def north (t : ℝ) : Set Plane := {z | t ≤ z.2}

structure Charge (m : Set Plane → ℝ) : Prop where
  positive : ∀ A, 0 ≤ m A
  full : m univ = 1
  mono : ∀ {A B}, A ⊆ B → m A ≤ m B
  union : ∀ A B, m (A ∪ B) ≤ m A + m B
  add : ∀ {A B}, Disjoint A B → m (A ∪ B) = m A + m B

def Matches (m : Set Plane → ℝ) (R : L → ℝ) (P X : ℝ → L) (S : Finset ℝ) :=
  (∀ s ∈ S, m (east s) = R (P s)) ∧
  (∀ t ∈ S, m (north t) = R (X t)) ∧
  (∀ s ∈ S, ∀ t ∈ S, m (east s ∩ north t) = R (P s ⊓ X t))

theorem grid (h : TailPair R P X) (S : Finset ℝ) :
    ∃ m, Charge m ∧ Matches m R P X S := by
  classical
  obtain ⟨E, hE, hm, hp, hx, hpx⟩ := finite_pair h S S 1 (R ∘ X)
    zero_le_one h.xmono h.xbound (fun s _ => (h.pbound s).2)
    (fun s _ => h.right s) (fun s _ => h.both s)
    (fun s _ t t' htt => (h.dy s t t' htt).2)
  let I := fun A : Set Plane => fun z => if z ∈ A then (1:ℝ) else 0
  have mono {f g : Plane → ℝ} (he : ∀ z, f z ≤ g z) : E f ≤ E g := by
    have a := hE (g-f) (fun z => sub_nonneg.mpr (he z))
    rwa [map_sub,sub_nonneg] at a
  refine ⟨fun A => E (I A),⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact fun A => hE _ fun z => by simp [I]; split <;> norm_num
  · simpa [I] using hm
  · intro A B hs
    apply mono
    intro z
    by_cases ha : z ∈ A
    · simp [I,ha,hs ha]
    · simp [I,ha]; split <;> norm_num
  · intro A B
    rw [← map_add]
    apply mono
    intro z
    by_cases a : z ∈ A <;> by_cases b : z ∈ B <;> norm_num [I,a,b]
  · intro A B hd
    rw [← map_add]
    congr 1
    funext z
    by_cases a : z ∈ A
    · simp [I,a,show z ∉ B from disjoint_left.mp hd a]
    · simp [I,a]
  · intro s hs
    simpa [I, east, bit] using hp s hs
  · intro t ht
    simpa [I, north, bit] using hx t ht
  · intro s hs t ht
    refine Eq.trans ?_ (hpx s hs t ht)
    refine congrArg E ?_
    funext z
    by_cases a : s ≤ z.1 <;> by_cases b : t ≤ z.2 <;> simp [I,east,north,bit,a,b]
end
end Graviterra.Midpoint.TailPair
