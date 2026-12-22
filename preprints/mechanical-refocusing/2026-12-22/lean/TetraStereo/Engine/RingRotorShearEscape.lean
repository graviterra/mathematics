import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorShearCriterion

/-!
# The launch velocities in one position fibre cannot diverge for weak growth at infinity
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

open Metric
open scoped NNReal
variable {D J : Set X} {B C E : ℝ}

variable {P : X × X → X × X} {A : X → X} {h : ℝ}

open Endpoint


/-- The intercept can depend arbitrarily on the time and the initial
position. The condition gives no local derivative ceiling. -/
def SmallTail (F : X → X) (h : ℝ) :=
  ∀ x, ∃ b : ℝ, ∀ y, ‖F y‖*h*h ≤ ‖y-x‖ / 4 + b

/-- A bound on every velocity reaching a given endpoint. -/
theorem fibre_bound (hf : Continuous F) (m : Motion F q v) (hh : 0 < h)
    {b : ℝ} (hg : ∀ y, ‖F y‖*h*h ≤ ‖y-q 0‖ / 4 + b) :
    2*‖v 0‖*h ≤ 3*‖q h - q 0‖ + 4*b := by
  have hq : Continuous q := continuous_iff_continuousAt.mpr fun t => (m.position t).continuousAt
  obtain ⟨s,hs,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := h)).exists_isMaxOn
    ⟨0,left_mem_Icc.mpr hh.le⟩ (hf.comp hq).norm.continuousOn
  let D := ‖F (q s)‖*h*h
  have dna := norm_nonneg (F (q s))
  have dist (r : ℝ) (hr : r ∈ Icc 0 h) :
      ‖q r - (q 0 + r • v 0)‖ ≤ D :=
    (Flight.ballistic (m.segment h) dna (fun t ht => hm ht) hr).trans
      (mul_le_mul_of_nonneg_left hr.2 (mul_nonneg dna hh.le))
  have hi : ‖q s - q 0‖ ≤ D + h*‖v 0‖ := by
    have hu := norm_sub_le_norm_sub_add_norm_sub (q s) (q 0 + s • v 0) (q 0)
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1] at hu
    exact hu.trans (add_le_add (dist s hs) (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)))
  have ho : h*‖v 0‖ ≤ D + ‖q h - q 0‖ := by
    have hu := norm_sub_le_norm_sub_add_norm_sub (q 0 + h • v 0) (q h) (q 0)
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hh,norm_sub_rev _ (q h)] at hu
    exact hu.trans (add_le_add (dist h (right_mem_Icc.mpr hh.le)) le_rfl)
  linarith only [hi,ho,show D ≤ ‖q s-q 0‖ / 4 + b from hg (q s)]

assert_kernel_only fibre_bound

end TetraStereo.Engine.RingSaddle.Passage
end
