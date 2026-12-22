import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Hitting a finite family of events

Pairwise intersection masses suffice for the second moment of the number
of hits. The probability space may be arbitrary.
-/

noncomputable section
open MeasureTheory
namespace Gaussian.Count

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ}

private def cross (p : ℝ) (A B : Set Ω) (x : Ω) : ℝ :=
  (A.indicator 1 x - p) * (B.indicator 1 x - p)

private lemma covariance {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hpa : μ.real A = p) (hpb : μ.real B = p) :
    Integrable (cross p A B) μ ∧
    (∫ x, cross p A B x ∂μ) = μ.real (A ∩ B) - p ^ 2 := by
  have h1 (S : Set Ω) (hs : MeasurableSet S) :
      Integrable (S.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have he : cross p A B = fun x =>
      (A ∩ B).indicator (1 : Ω → ℝ) x - p * A.indicator 1 x -
        p * B.indicator 1 x + p ^ 2 := by
    funext x
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;>
      simp [cross, Set.indicator, hx, hy] <;> ring
  have hi := h1 _ (ha.inter hb)
  have hu := (h1 _ ha).const_mul p
  have hv := (h1 _ hb).const_mul p
  rw [he]
  refine ⟨(((hi.sub' hu).sub' hv).add (integrable_const _)), ?_⟩
  rw [integral_add ((hi.sub' hu).sub' hv) (integrable_const _),
    integral_sub (hi.sub' hu) hv, integral_sub hi hu,
    integral_const_mul, integral_const_mul, integral_indicator_one (ha.inter hb),
    integral_indicator_one ha, integral_indicator_one hb, hpa, hpb,
    integral_const, probReal_univ, one_smul]
  ring

/-- The missed probability is bounded by the reciprocal expected number of hits. -/
theorem miss_le [Fintype ι] {A : ι → Set Ω}
    (hN : 0 < Fintype.card ι) (hp : 0 < p) (hm : ∀ i, MeasurableSet (A i))
    (h : ∀ i, μ.real (A i) = p)
    (hpair : ∀ i j, i ≠ j → μ.real (A i ∩ A j) = p ^ 2) :
    1 - μ.real (⋃ i, A i) ≤ 1 / (Fintype.card ι * p) := by
  classical
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr hN
  let C (i j : ι) := cross p (A i) (A j)
  have hc (i j : ι) := covariance (hm i) (hm j) (h i) (h j)
  have hi (i : ι) : ∀ j ∈ Finset.univ, Integrable (C i j) μ := fun j _ => (hc i j).1
  have hr : ∀ i ∈ Finset.univ, Integrable (fun x => ∑ j, C i j x) μ :=
    fun i _ => integrable_finset_sum _ (hi i)
  have hvar : (∫ x, ∑ i, ∑ j, C i j x ∂μ) = n * (p - p ^ 2) := by
    rw [integral_finset_sum _ hr]
    calc
      _ = ∑ _ : ι, (p - p ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finset_sum _ (hi i), Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · rw [(hc i i).2, Set.inter_self, h]
        · intro j _ hji
          rw [(hc i j).2, hpair i j hji.symm, sub_self]
      _ = _ := by simp [n, mul_sub]
  let U := ⋃ i, A i
  have hmU : MeasurableSet U := MeasurableSet.iUnion hm
  have he (x : Ω) : Uᶜ.indicator (fun _ => (n * p) ^ 2) x ≤ ∑ i, ∑ j, C i j x := by
    have hid : (∑ i, ∑ j, C i j x) = (∑ i, ((A i).indicator 1 x - p)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp only [C, cross, Finset.mul_sum]
    rw [hid]
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      exact sq_nonneg _
    · have hmiss : ∀ i, x ∉ A i := fun i hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
      rw [Set.indicator_of_mem hx]
      simp [Set.indicator_of_notMem (hmiss _), n]
  have hbound := integral_mono ((integrable_const _).indicator hmU.compl)
    (integrable_finset_sum _ hr) he
  rw [integral_indicator_const _ hmU.compl, probReal_compl_eq_one_sub hmU,
    smul_eq_mul, hvar] at hbound
  have hnp := mul_pos hn hp
  apply (le_div_iff₀ hnp).mpr
  apply le_of_mul_le_mul_right _ hnp
  change (1 - μ.real U) * (n * p) * (n * p) ≤ 1 * (n * p)
  nlinarith only [hbound, mul_nonneg hn.le (sq_nonneg p)]

#print axioms miss_le
end Gaussian.Count
