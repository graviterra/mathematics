import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassNewton
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Continuous dependence of complete Newton trajectories from a local tube bound
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open Metric Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {H : X → X} {f g : ℝ → X}

omit [FiniteDimensional ℝ X] in
/-- First contact with the edge of a tube would violate Grönwall's bound
on the preceding segment. No global Lipschitz constant is required. -/
theorem tube {B ε : ℝ} {K : NNReal}
    (df : ∀ t, HasDerivAt f (H (f t)) t) (dg : ∀ t, HasDerivAt g (H (g t)) t)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ B)
    (hk : LipschitzOnWith K H (closedBall 0 (B+1)))
    (he : ε ≤ 1) (h0 : dist (f 0) (g 0) * exp K < ε) :
    dist (f 1) (g 1) < ε := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  let S := Icc (0:ℝ) 1 ∩ (fun t => dist (f t) (g t)) ⁻¹' Ici ε
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage (cf.dist cg))
  by_contra! hn
  obtain ⟨r,hr,hmin⟩ := hc.exists_isLeast ⟨1,right_mem_Icc.mpr zero_le_one,hn⟩
  have sub : Ico (0:ℝ) r ⊆ Icc 0 1 := Ico_subset_Icc_self.trans (Icc_subset_Icc_right hr.1.2)
  have bound (t : ℝ) (ht : t ∈ Ico 0 r) : f t ∈ closedBall 0 (B+1) := by
    rw [mem_closedBall,dist_zero_right]
    exact (hf t (sub ht)).trans (le_add_of_nonneg_right zero_le_one)
  have within (t : ℝ) (ht : t ∈ Ico 0 r) : g t ∈ closedBall 0 (B+1) := by
    have lt : dist (f t) (g t) < ε := by
      by_contra! h
      exact ht.2.not_ge (hmin (show t ∈ S from ⟨sub ht,h⟩))
    rw [mem_closedBall,dist_zero_right]
    rw [dist_eq_norm] at lt
    linarith only [norm_le_norm_sub_add (g t) (f t),norm_sub_rev (f t) (g t),hf t (sub ht),he,lt]

  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => H)
    (s := fun _ => closedBall 0 (B+1)) (fun _ _ => hk)
    cf.continuousOn (fun t _ => (df t).hasDerivWithinAt) bound
    cg.continuousOn (fun t _ => (dg t).hasDerivWithinAt) within le_rfl r (right_mem_Icc.mpr hr.1.1)
  have hc' : exp ((K:ℝ)*(r-0)) ≤ exp K := by
    rw [exp_le_exp,sub_zero]
    exact mul_le_of_le_one_right (by positivity) hr.1.2
  exact (show ε ≤ dist (f r) (g r) from hr.2).not_gt
    ((h.trans (mul_le_mul_of_nonneg_left hc' dist_nonneg)).trans_lt h0)

theorem joint {Z : Type*} [TopologicalSpace Z] {w : Z → ℝ → X}
    (hh : ContDiff ℝ 1 H) (hw : ∀ z t, HasDerivAt (w z) (H (w z t)) t)
    (hi : Continuous (fun z => w z 0)) : Continuous (fun z => w z 1) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hc : Continuous (w z) := continuous_iff_continuousAt.mpr fun t => (hw z t).continuousAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hc.continuousOn
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 (B+1)) hh.locallyLipschitz.locallyLipschitzOn
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have hc' : Continuous (fun y => dist (w z 0) (w y 0) * exp K) :=
    (continuous_const.dist hi).mul continuous_const
  have h0 : dist (w z 0) (w z 0) * exp K < min ε 1 := by simp [hε]
  filter_upwards [hc'.continuousAt.eventually (gt_mem_nhds h0)] with y hy
  rw [dist_comm]
  exact (tube (hw z) (hw y) hB hK (min_le_right ε 1) hy).trans_le (min_le_left _ _)


assert_kernel_only tube
assert_kernel_only joint

end TetraStereo.Engine.RingSaddle.Passage
end
