import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorIslandForce

/-!
# Crossing a forbidden level is impossible even if the exterior field is arbitrary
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

/-- A derivative condition *only below* the barrier suffices. -/
theorem never_cross {f : ℝ → ℝ} (hf : Continuous f) (hi : f 0 < B)
    (hd : ∀ t, f t < B → HasDerivAt f 0 t) (t : ℝ) : f t < B := by
  obtain ⟨A,ha,hb⟩ := exists_between hi
  let g := fun s => expNegInvGlue (A - f s)
  have dg (s : ℝ) : HasDerivAt g 0 s := by
    rcases lt_or_ge (f s) B with h | h
    · have p := ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) (A-f s)).hasDerivAt
      simpa [g,Function.comp_def] using p.comp s ((hd s h).const_sub A)
    · refine (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds (hb.trans_le h))] with r hr
      exact expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hr.le)
  have h : g t = g 0 := is_const_of_deriv_eq_zero
    (fun r => (dg r).differentiableAt) (fun r => (dg r).deriv) t 0
  by_contra! hn
  have hz : g t = 0 := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (hb.le.trans hn))
  exact (expNegInvGlue.pos_of_pos (sub_pos.mpr ha)).ne (hz.symm.trans h)

/-- Matching the force below a barrier transports every entire motion
from below that energy, including those of otherwise irregular fields. -/
theorem Work.transport (h : Work F U) (he : ∀ x, U x < B → F x = G x)
    (hi : kinetic (v 0) + U (q 0) < B) :
    Motion G q v ↔ Motion F q v := by
  have low (t : ℝ) (ht : kinetic (v t) + U (q t) < B) : U (q t) < B :=
    (le_add_of_nonneg_left (show 0 ≤ kinetic (v t) by unfold kinetic; positivity)).trans_lt ht
  constructor
  · intro m
    have hv := continuous_iff_continuousAt.mpr fun t => (m.velocity t).continuousAt
    have hq := continuous_iff_continuousAt.mpr fun t => (m.position t).continuousAt
    have hl (t : ℝ) : kinetic (v t) + U (q t) < B := by
      refine never_cross (f := fun s => kinetic (v s) + U (q s))
        (by unfold kinetic; exact (hv.norm.pow 2 |>.div_const _).add (h.diff.continuous.comp hq))
        hi (fun s hs => ?_) t
      have dv : HasDerivAt v (F (q s)) s := by rw [he _ (low _ hs)]; exact m.velocity s
      convert (dv.norm_sq.div_const 2).add ((h (q s)).comp_hasDerivAt s (m.position s)) using 1
      simp only [innerSL_apply_apply,inner_neg_right,real_inner_comm (v s)]
      ring
    exact ⟨m.position,fun t => (he _ (low _ (hl t))).symm ▸ m.velocity t⟩
  · intro m
    refine ⟨m.position,fun t => ?_⟩
    rw [← he _ (low _ ((m.energy h 0 t).trans_lt hi))]
    exact m.velocity t

assert_kernel_only never_cross
assert_kernel_only Work.transport

end TetraStereo.Engine.RingSaddle.Passage
end
