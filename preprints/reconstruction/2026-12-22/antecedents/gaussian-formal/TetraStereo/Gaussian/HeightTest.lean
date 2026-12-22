import TetraStereo.Gaussian.Tail
import TetraStereo.Gaussian.Obstruction

/-! A floor at two and seven height readings. -/
noncomputable section
open MeasureTheory Filter Set
namespace Gaussian.HeightTest
open Obstruction Tail

variable {L : Type*} [Lattice L] {d : L → ℝ}

def contrast (r : ℝ → ℝ) (a : ℝ) :=
  r a - 3 * upper a + 3 * (upper a)^2

theorem negative {H U V W : ℝ → L}
    (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (ranks : ∀ a ≥ (2 : ℝ), d (H a) = common a ∧ d (U a) = upper a ∧
      d (V a) = upper a ∧ d (W a) = upper a ∧
      d (U a ⊓ V a) = (upper a)^2 ∧ d (U a ⊓ W a) = (upper a)^2 ∧
      d (V a ⊓ W a) = (upper a)^2)
    (split : ∀ a ≥ (2 : ℝ), Splits (H a) (U a) (V a) ∧
      Splits (H a) (U a) (W a) ∧ Splits (H a) (V a) (W a))
    (hi : IntegrableOn (contrast (fun a => d (U a ⊔ V a ⊔ W a))) (Ici 2)) :
    (∫ a in Ici (2 : ℝ), contrast (fun t => d (U t ⊔ V t ⊔ W t)) a) < 0 := by
  let f := contrast (fun t => d (U t ⊔ V t ⊔ W t))
  have point (a : ℝ) (ha : 2 ≤ a) : f a < 0 := by
    obtain ⟨hH,hU,hV,hW,b₁,b₂,b₃⟩ := ranks a ha
    obtain ⟨s₁,s₂,s₃⟩ := split a ha
    obtain ⟨hu,hv,hw⟩ := intersection_ranks modular hH s₁ s₂ s₃ b₁ b₂ b₃
    have h := rank_bound mono modular hH hU hV hW hu hv hw (gap_at ha)
    exact h.1.trans_lt h.2
  have nn : 0 ≤ᵐ[volume.restrict (Ici 2)] (-f) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
    exact neg_nonneg.mpr (point a ha).le
  have pos : 0 < ∫ a in Ici (2:ℝ), (-f) a := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae nn hi.neg]
    have sub : Ici 2 ⊆ Function.support (-f) :=
      fun a ha => ne_of_gt (neg_pos.mpr (point a ha))
    rw [inter_eq_self_of_subset_right sub, Real.volume_Ici]
    exact ENNReal.zero_lt_top
  simpa only [Pi.neg_apply, integral_neg, neg_pos] using pos

def sample (x y z : ℝ) :=
  max (max x y) z - max x y - max x z - max y z + x + y + z - 2

theorem sample_min (x y z : ℝ) :
    sample x y z = min (min x y) z - 2 := by
  unfold sample
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h]
    linarith [min_add_max x z]
  · rw [max_eq_left h, min_eq_right h]
    linarith [min_add_max y z]

theorem classical_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x y z : Ω → ℝ) :
    0 ≤ ∫ w, sample (max 2 (x w)) (max 2 (y w)) (max 2 (z w)) ∂μ := by
  apply integral_nonneg
  intro w
  change (0:ℝ) ≤ sample (max 2 (x w)) (max 2 (y w)) (max 2 (z w))
  rw [sample_min]
  exact sub_nonneg.mpr (le_min (le_min (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))

#print axioms negative
#print axioms classical_nonneg
end Gaussian.HeightTest
