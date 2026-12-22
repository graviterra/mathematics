import TetraStereo.Gaussian.Signed
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Comparable pairs only. Compare the two positive cuts with the
cut of the full pair at their weighted sum. The mixed-sign comparison
uses the opposite full coordinate. No positive pair law is assumed. -/
noncomputable section
open MeasureTheory Set
namespace Gaussian.Separator
variable {L : Type*} [Lattice L] {d : L → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def X (a : ℝ) := (Ici a) ×ˢ (univ : Set ℝ)
def Y (b : ℝ) := (univ : Set ℝ) ×ˢ (Ici b)
def plane (a b c e : ℝ) := {z : ℝ × ℝ | c*a + e*b ≤ c*z.1 + e*z.2}

/-- Four (O2) pairs in standard normal coordinates. The reversed
cut uses a strict inequality in these formulas, since its boundary
has measure zero. The rank of the two positive cuts together is absent. -/
structure Frame (d : L → ℝ) (μ : Measure ℝ) (A U V H : L) (a b c e : ℝ) : Prop where
  first : d A = μ.real (Ici a)
  second : d U = μ.real (Ici b)
  full : d H = (μ.prod μ).real (plane a b c e)
  one : d (A ⊓ H) = (μ.prod μ).real (X a ∩ plane a b c e)
  two : d (U ⊓ H) = (μ.prod μ).real (Y b ∩ plane a b c e)
  mixed : d (A ⊓ V) = (μ.prod μ).real (Ici a ×ˢ (Ici b)ᶜ)

def Law (d : L → ℝ) (μ : Measure ℝ) (A U V : L) : Prop :=
  ∃ H a b c e, 0 < c ∧ 0 < e ∧ Frame d μ A U V H a b c e

variable {A U V : L}
theorem separate (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (orth : d (U ⊓ V) = 0) (h : Law d μ A U V) :
    d (A ⊓ U) = d A * d U ∧ Signed.Splits d U V A := by
  obtain ⟨H,a,b,c,e,hc,he,g⟩ := h
  apply Signed.of_mixed mono modular orth
  · rw [g.mixed,measureReal_prod_prod,probReal_compl_eq_one_sub measurableSet_Ici,
      g.first,g.second]
  have mx : MeasurableSet (X a) := measurableSet_Ici.prod MeasurableSet.univ
  have mp : MeasurableSet (plane a b c e) := measurableSet_le measurable_const
    ((measurable_fst.const_mul c).add (measurable_snd.const_mul e))
  have union : X a ∩ plane a b c e ∪ Y b ∩ plane a b c e = plane a b c e := by
    refine le_antisymm (union_subset inter_subset_right inter_subset_right) ?_
    intro z hz
    by_cases hx : a ≤ z.1
    · exact .inl ⟨⟨hx,mem_univ _⟩,hz⟩
    refine .inr ⟨⟨mem_univ _,?_⟩,hz⟩
    change b ≤ z.2
    change c*a + e*b ≤ c*z.1 + e*z.2 at hz
    by_contra! hy
    exact (add_lt_add (mul_lt_mul_of_pos_left (lt_of_not_ge hx) hc)
      (mul_lt_mul_of_pos_left hy he)).not_ge hz
  have both : (X a ∩ plane a b c e) ∩ (Y b ∩ plane a b c e) = Ici a ×ˢ Ici b := by
    ext z
    constructor
    · intro h; exact ⟨h.1.1.1,h.2.1.2⟩
    · rintro ⟨h,k⟩
      have hz : z ∈ plane a b c e := add_le_add (mul_le_mul_of_nonneg_left h hc.le)
        (mul_le_mul_of_nonneg_left k he.le)
      exact ⟨⟨⟨h,mem_univ _⟩,hz⟩,⟨⟨mem_univ _,k⟩,hz⟩⟩
  have m := measureReal_union_add_inter' (μ := μ.prod μ) (t := Y b ∩ plane a b c e) (mx.inter mp)
  rw [union,both,measureReal_prod_prod,← g.full,← g.first,← g.second,← g.one,← g.two] at m
  have l := mono (show (A ⊓ H) ⊔ (U ⊓ H) ≤ H from sup_le inf_le_right inf_le_right)
  have r := mono (show A ⊓ H ⊓ (U ⊓ H) ≤ A ⊓ U from inf_le_inf inf_le_left inf_le_left)
  linarith only [l,r,m,modular (A ⊓ H) (U ⊓ H)]
#print axioms separate
end Gaussian.Separator
