import TetraStereo.Gaussian.Diagonal
import TetraStereo.Gaussian.Triangle

/-!
# Comparing the height of three nested flags with the flat value

The comparison profile uses two independent unit normals. No law of a
pair of the three flags is needed. The nested law itself gives reflection
by swapping the two independent coordinates of the difference. The
Gaussian gap supplies an integrable envelope for all three heights.
-/

noncomputable section
open MeasureTheory Set Real
namespace Gaussian.Compare
open Tail Triangle

def pair (a : ℝ) := 2 * upper a - upper a ^ 2

variable {L : Type*} [Lattice L] {d : L → ℝ} {U V W H : ℝ → L} {B : Bell}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem reflect (nu : Nested B d U H) (a : ℝ) : upper (-a) + upper a = 1 := by
  let T := Prod.swap ⁻¹' X a
  have hm (x : ℝ) : MeasurableSet (X x) :=
    measurableSet_le measurable_const (measurable_fst.sub measurable_snd)
  have ht : MeasurableSet T := measurable_swap (hm a)
  have he : (B.μ.prod B.μ).real T = (B.μ.prod B.μ).real (X a) := by
    unfold T Measure.real
    rw [← Measure.map_apply measurable_swap (hm a), Measure.prod_swap]
  have hu : X (-a) ∪ T = univ := by
    apply eq_univ_of_forall
    intro z
    change -a ≤ z.1 - z.2 ∨ a ≤ z.2 - z.1
    by_cases h : -a ≤ z.1 - z.2
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hd : AEDisjoint (B.μ.prod B.μ) (X (-a)) T := by
    apply Measure.measure_prod_null_of_ae_null ((hm _).inter ht)
    refine Filter.Eventually.of_forall fun x =>
      measure_mono_null ?_ (measure_singleton (x + a))
    intro y hy
    change -a ≤ x - y ∧ a ≤ y - x at hy
    exact show y = x + a by linarith [hy.1, hy.2]
  have h := measureReal_union₀ ht.nullMeasurableSet hd
  rw [hu, probReal_univ, he, ← nu.fst, ← nu.fst, nu.unit, nu.unit] at h
  exact h.symm

theorem reflect_common (B : Bell) (a : ℝ) : common (-a) + common a = 1 := by
  rw [← B.left, ← B.right, ← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
  ring

private lemma density_integrable : Integrable (fun x : ℝ => exp (-(x^2)/2)) := by
  have hi : IntegrableOn (fun x : ℝ => exp (-(x^2)/2)) (Ici 0) := by
    have h := (Normal.upper_integrable 0).const_mul (√(2 * π))
    simpa only [mul_div_cancel₀ _ (by positivity : √(2 * π) ≠ 0)] using h
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union]
  refine ⟨?_, hi⟩
  have h := ((integrable_indicator_iff measurableSet_Ici).mpr hi).comp_mul_left'
    (show (-1 : ℝ) ≠ 0 by norm_num)
  refine h.integrableOn.congr_fun ?_ measurableSet_Iio
  intro x hx
  have hx' : -x ∈ Ici (0 : ℝ) := by simpa only [mem_Ici, neg_nonneg] using (mem_Iio.mp hx).le
  simp only [neg_one_mul, indicator_of_mem hx', neg_sq]

private lemma upper_decay (x : ℝ) (hx : 2 ≤ x) : upper x ≤ exp (-(x^2)/2) := by
  have h := (gap_at hx).trans_le (Normal.common_upper (by linarith : 1 ≤ x))
  have he : exp (-(x^2)/2) ^ 2 = exp (-(x^2)) := by
    rw [sq, ← exp_add]; congr 1; ring
  nlinarith [exp_pos (-(x^2)/2), sq_nonneg (upper x)]

private lemma integrable_rank {r : ℝ → ℝ} (hm : Measurable r)
    (h : ∀ x, 0 ≤ r x ∧ r x ≤ 1 ∧ r x ≤ 3 * upper x ∧ 1 - r x ≤ 3 * upper (-x)) :
    Integrable (centered r) := by
  apply (density_integrable.const_mul (3 * exp 2)).mono'
  · exact (hm.sub (Measurable.ite measurableSet_Iio measurable_const measurable_const)).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, centered, mul_assoc, ← exp_add]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h x
  by_cases hx : 2 ≤ |x|
  · have le : upper |x| ≤ exp (2 + -(x^2)/2) := by
      apply (upper_decay _ hx).trans
      rw [sq_abs]
      exact exp_le_exp.mpr (by linarith)
    by_cases hn : x < 0
    · rw [abs_of_neg hn] at le
      rw [if_pos hn, abs_of_nonpos (sub_nonpos.mpr h₁)]
      linarith
    · rw [abs_of_nonneg (le_of_not_gt hn)] at le
      rw [if_neg hn, sub_zero, abs_of_nonneg h₀]
      linarith
  · have he : 1 ≤ exp (2 + -(x^2)/2) := by
      apply one_le_exp_iff.mpr
      have h' := abs_lt.mp (lt_of_not_ge hx)
      nlinarith [h'.1, h'.2]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

variable (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (cap : ∀ x, d x ≤ 1)
    (right : ∀ x, ν.real (Ici x) = upper x)
    (nu : Nested B d U H) (nv : Nested B d V H) (nw : Nested B d W H)
    (gu : Average ν d U H) (gv : Average ν d V H) (gw : Average ν d W H)
    (au : Antitone U) (av : Antitone V) (aw : Antitone W)
include mono modular cap right nu nv nw gu gv gw au av aw

theorem profiles :
    Triangle.Profiles (centered fun a => d (U a ⊔ V a ⊔ W a)) (centered pair) (centered common) := by
  have hu : Antitone upper := by
    intro x y h
    rw [← nu.unit, ← nu.unit]
    exact mono (au h)
  have hq : Antitone common := by
    intro x y h
    rw [← B.right, ← B.right]
    exact measureReal_mono (Ici_subset_Ici.mpr h)
  have qle (a : ℝ) : common a ≤ 3 * upper a := by
    linarith only [mono (inf_le_left : U a ⊓ H a ≤ U a), nu.unit a, nu.full a,
      gu.diagonal right a, sq_nonneg (upper a), Normal.upper_nonneg a]
  have lower (a : ℝ) : upper a ≤ d (U a ⊔ V a ⊔ W a) :=
    (nu.unit a).symm.le.trans (mono (le_sup_left.trans le_sup_left))
  have bound := Diagonal.bound mono modular right nu nv nw gu gv gw
  refine ⟨integrable_rank ?_ ?_, integrable_rank ?_ ?_, integrable_rank hq.measurable ?_, ?_, ?_⟩
  · exact Antitone.measurable fun _ _ h => mono (sup_le_sup (sup_le_sup (au h) (av h)) (aw h))
  · intro a
    refine ⟨(Normal.upper_nonneg a).trans (lower a), cap _, ?_, ?_⟩
    · linarith only [bound a, Normal.common_nonneg a, sq_nonneg (upper a)]
    · linarith only [reflect nu a, lower a, Normal.upper_nonneg (-a)]
  · exact (measurable_const.mul hu.measurable).sub (hu.measurable.pow_const _)
  · intro a
    unfold pair
    have h := (nu.unit a).symm.le.trans (cap _)
    have h' := Normal.upper_nonneg a
    have hh : upper a ^ 2 ≤ upper a := by nlinarith
    exact ⟨by linarith, by nlinarith [sq_nonneg (1 - upper a)], by linarith [sq_nonneg (upper a)],
      by linarith [reflect nu a, Normal.upper_nonneg (-a)]⟩
  · intro a
    exact ⟨Normal.common_nonneg a, (nu.full a).symm.le.trans (cap _), qle a,
      by linarith only [reflect_common B a, qle (-a)]⟩
  · intro a
    unfold centered pair
    linarith only [bound a]
  · intro a ha
    simp only [centered, pair, if_pos (show a < 0 by linarith)]
    refine ⟨sub_nonpos.mpr (cap _), ?_, by linarith [reflect_common B a]⟩
    rw [show upper (-a) = 1 - upper a by linarith [reflect nu a]]
    ring

theorem strict :
    2 * (∫ a, centered (fun x => d (U x ⊔ V x ⊔ W x)) a) < 3 * (∫ a, centered pair a) := by
  have h := Triangle.strict (profiles mono modular cap right nu nv nw gu gv gw au av aw)
  rw [centered_zero (fun a _ => reflect_common B a), sub_zero] at h
  exact h

theorem below_flat {f : ℝ} (flat : 2 * f = 3 * (∫ a, centered pair a)) :
    (∫ a, centered (fun x => d (U x ⊔ V x ⊔ W x)) a) < f :=
  Triangle.below_flat (profiles mono modular cap right nu nv nw gu gv gw au av aw)
    (centered_zero (fun a _ => reflect_common B a)) flat

#print axioms reflect
#print axioms reflect_common
#print axioms profiles
#print axioms strict
#print axioms below_flat
end Gaussian.Compare
