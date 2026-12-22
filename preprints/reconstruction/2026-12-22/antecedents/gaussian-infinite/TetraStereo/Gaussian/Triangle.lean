import TetraStereo.Gaussian.Tail

/-!
# A strict height deficit for a triangle

The midpoint cut need only lie below each pair join. Two applications of
modularity give a bound for the triple at every threshold. Below −2 the
ambient rank cap improves the bound by a positive Gaussian tail integral.
The flat comparison uses just its unit-scale identity on the triangle.
-/

noncomputable section
namespace Gaussian.Triangle
open MeasureTheory Set

/-- The join of the first pair with the intersection of the other two
contains all three cuts. This avoids a simultaneous splitting assumption. -/
theorem rank_bound {L : Type*} [Lattice L] {d : L → ℝ} {H U V W : L}
    (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (huv : H ≤ U ⊔ V) (huw : H ≤ U ⊔ W) (hvw : H ≤ V ⊔ W) :
    2 * d (U ⊔ V ⊔ W) ≤ d (U ⊔ V) + d (U ⊔ W) + d (V ⊔ W) - d H := by
  let D := (U ⊔ W) ⊓ (V ⊔ W)
  have hw : W ≤ D := le_inf le_sup_right le_sup_right
  have h₁ := mono (show H ≤ (U ⊔ V) ⊓ D from le_inf huv (le_inf huw hvw))
  have h₂ := mono (sup_le_sup (le_refl (U ⊔ V)) hw)
  have h₃ := mono (show U ⊔ V ⊔ W ≤ (U ⊔ W) ⊔ (V ⊔ W) from
    sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h₄ : d ((U ⊔ W) ⊔ (V ⊔ W)) + d D = d (U ⊔ W) + d (V ⊔ W) :=
    modular _ _
  linarith only [h₁, h₂, h₃, h₄, modular (U ⊔ V) D]

/-- The same positive quantity is lost for every admissible triangle. -/
def deficit : ℝ := ∫ a in Iic (-2 : ℝ), Tail.common (-a) - 3 * Tail.upper (-a) ^ 2

variable {R P Q : ℝ → ℝ}

/-- Integrable ranks after subtracting the unit step at negative thresholds.
R is the triple, P the common pair profile and Q the midpoint. -/
structure Profiles (R P Q : ℝ → ℝ) : Prop where
  triple : Integrable R
  pair : Integrable P
  midpoint : Integrable Q
  bound : ∀ a, 2 * R a ≤ 3 * P a - Q a
  tail : ∀ a ≤ (-2 : ℝ), R a ≤ 0 ∧ P a = -(Tail.upper (-a) ^ 2) ∧ Q a = -Tail.common (-a)

/-- Integrability of the tail difference follows from the pair and midpoint
profiles. No additional convergence assumption is required. -/
theorem quantitative (h : Profiles R P Q) :
    0 < deficit ∧ 2 * (∫ a, R a) + deficit ≤ 3 * (∫ a, P a) - ∫ a, Q a := by
  let g := fun a : ℝ => Tail.common (-a) - 3 * Tail.upper (-a) ^ 2
  have hi : Integrable (fun a => 3 * P a - Q a) := (h.pair.const_mul 3).sub h.midpoint
  have hig : IntegrableOn g (Iic (-2)) := by
    refine hi.integrableOn.congr_fun ?_ measurableSet_Iic
    intro a ha
    obtain ⟨_, hp, hq⟩ := h.tail a ha
    dsimp [g]
    rw [hp, hq]
    ring
  have pos (a : ℝ) (ha : a ≤ -2) : 0 < g a :=
    sub_pos.mpr (Tail.gap_at (by linarith : 2 ≤ -a))
  constructor
  · have nn : 0 ≤ᵐ[volume.restrict (Iic (-2))] g := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with a ha
      exact (pos a ha).le
    change 0 < ∫ a in Iic (-2 : ℝ), g a
    rw [setIntegral_pos_iff_support_of_nonneg_ae nn hig]
    have sub : Iic (-2) ⊆ Function.support g := fun a ha => (pos a ha).ne'
    rw [inter_eq_self_of_subset_right sub, Real.volume_Iic]
    exact ENNReal.zero_lt_top
  · have hg := (integrable_indicator_iff measurableSet_Iic).mpr hig
    have cmp : (∫ a, 2 * R a + (Iic (-2 : ℝ)).indicator g a) ≤ ∫ a, 3 * P a - Q a := by
      apply integral_mono ((h.triple.const_mul 2).add hg) hi
      intro a
      simp only [Pi.add_apply]
      by_cases ha : a ∈ Iic (-2 : ℝ)
      · obtain ⟨hr, hp, hq⟩ := h.tail a ha
        rw [indicator_of_mem ha, hp, hq]
        dsimp [g]
        linarith
      · rw [indicator_of_notMem ha, add_zero]
        exact h.bound a
    rw [integral_add (h.triple.const_mul 2) hg, integral_indicator measurableSet_Iic,
      integral_sub (h.pair.const_mul 3) h.midpoint, integral_const_mul, integral_const_mul] at cmp
    exact cmp

theorem strict (h : Profiles R P Q) :
    2 * (∫ a, R a) < 3 * (∫ a, P a) - ∫ a, Q a := by
  obtain ⟨pos, le⟩ := quantitative h
  linarith

theorem below_flat (h : Profiles R P Q) (zero : (∫ a, Q a) = 0)
    {f : ℝ} (flat : 2 * f = 3 * (∫ a, P a)) : (∫ a, R a) < f := by
  linarith [strict h]

/-- Convert a normalized rank into the integrand for its height. -/
def centered (r : ℝ → ℝ) (a : ℝ) := r a - if a < 0 then 1 else 0

/-- Reflection symmetry of the midpoint law gives the zero height used
in the flat comparison, independently of the convention at zero. -/
theorem centered_zero {q : ℝ → ℝ} (symm : ∀ a > (0 : ℝ), q (-a) + q a = 1) :
    (∫ a, centered q a) = 0 := by
  have hodd : (∫ a, centered q (-a)) = ∫ a, -centered q a := by
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ a : ℝ, a ≠ 0 by simp [ae_iff]] with a ha
    rcases lt_or_gt_of_ne ha with hn | hp
    · have h := symm (-a) (neg_pos.mpr hn)
      rw [neg_neg] at h
      simp only [centered, if_pos hn, if_neg (neg_pos.mpr hn).not_gt]
      linarith
    · simp only [centered, if_neg hp.not_gt, if_pos (neg_neg_of_pos hp)]
      linarith [symm a hp]
  have reflected : (∫ a, centered q (-a)) = ∫ a, centered q a := by
    simpa using Measure.integral_comp_mul_left (centered q) (-1)
  rw [reflected, integral_neg] at hodd
  linarith

/-- Interface from cuts in a modular rank lattice to the strict comparison.
The cut laws and convergence are hypotheses on the given realization. -/
theorem of_ranks {L : Type*} [Lattice L] {d : L → ℝ} {H U V W : ℝ → L}
    (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (cap : ∀ x, d x ≤ 1)
    (inside : ∀ a, H a ≤ U a ⊔ V a ∧ H a ≤ U a ⊔ W a ∧ H a ≤ V a ⊔ W a)
    (pairs : ∀ a, d (U a ⊔ W a) = d (U a ⊔ V a) ∧ d (V a ⊔ W a) = d (U a ⊔ V a))
    (tails : ∀ a ≤ (-2 : ℝ), d (U a ⊔ V a) = 1 - Tail.upper (-a) ^ 2 ∧
      d (H a) = 1 - Tail.common (-a))
    (hr : Integrable (centered fun a => d (U a ⊔ V a ⊔ W a)))
    (hp : Integrable (centered fun a => d (U a ⊔ V a)))
    (hq : Integrable (centered fun a => d (H a))) :
    Profiles (centered fun a => d (U a ⊔ V a ⊔ W a)) (centered fun a => d (U a ⊔ V a))
      (centered fun a => d (H a)) := by
  refine ⟨hr, hp, hq, ?_, ?_⟩
  · intro a
    obtain ⟨huv, huw, hvw⟩ := inside a
    have h := rank_bound mono modular huv huw hvw
    rw [(pairs a).1, (pairs a).2] at h
    unfold centered
    linarith
  · intro a ha
    obtain ⟨hp', hq'⟩ := tails a ha
    simp only [centered, if_pos (by linarith : a < 0), hp', hq']
    exact ⟨sub_nonpos.mpr (cap _), by ring, by ring⟩

#print axioms rank_bound
#print axioms quantitative
#print axioms strict
#print axioms below_flat
#print axioms centered_zero
#print axioms of_ranks

end Gaussian.Triangle
