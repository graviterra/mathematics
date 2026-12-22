import TetraStereo.KernelOnly
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Ring

/-!
# A first variation estimate without a global Lipschitz hypothesis

A difference of two nearby trajectories is an approximate solution of
the variational equation. The residual is small relative to that very
difference. Two applications of Grönwall give a bound relative to the
initial separation instead.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Filter Real
open scoped Topology

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {d D w : ℝ → Y} {A : ℝ → Y →L[ℝ] Y} {K ε : ℝ}

theorem growth (hd : ∀ t, HasDerivAt d (D t) t)
    (hk : ∀ t ∈ Icc (0:ℝ) 1, ‖A t‖ ≤ K)
    (he : ε ≤ 1) (hr : ∀ t ∈ Icc (0:ℝ) 1, ‖D t - A t (d t)‖ ≤ ε * ‖d t‖)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖d t‖ ≤ exp (K+1) * ‖d 0‖ := by
  have h₀ : 0 ≤ K := (norm_nonneg _).trans (hk 0 (left_mem_Icc.mpr zero_le_one))
  have hD (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ‖D s‖ ≤ (K+1) * ‖d s‖ + 0 := by
    have hs' := Ico_subset_Icc_self hs
    have ht' := (A s).le_of_opNorm_le (hk s hs') (d s)
    have he' := (hr s hs').trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    linarith only [norm_le_norm_sub_add (D s) (A s (d s)),ht',he']
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn fun s _ => hd s)
    (fun s _ => (hd s).hasDerivWithinAt) le_rfl hD t ht
  rw [gronwallBound_ε0,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) ht.2)) (norm_nonneg _))

theorem error (hd : ∀ t, HasDerivAt d (D t) t)
    (hw : ∀ t, HasDerivAt w (A t (w t)) t) (h₀ : d 0 = w 0)
    (hk : ∀ t ∈ Icc (0:ℝ) 1, ‖A t‖ ≤ K) (hp : 0 < ε)
    (he : ε ≤ 1) (hr : ∀ t ∈ Icc (0:ℝ) 1, ‖D t - A t (d t)‖ ≤ ε * ‖d t‖) :
    ‖d 1 - w 1‖ ≤ gronwallBound 0 K (ε * exp (K+1)) 1 * ‖d 0‖ := by
  have hb (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
      ‖D s - A s (w s)‖ ≤ K * ‖d s - w s‖ + ε * exp (K+1) * ‖d 0‖ := by
    have hs' := Ico_subset_Icc_self hs
    have ht' := (A s).le_of_opNorm_le (hk s hs') (d s - w s)
    rw [map_sub] at ht'
    have he' := (hr s hs').trans
      (mul_le_mul_of_nonneg_left (growth hd hk he hr s hs') hp.le)
    rw [← mul_assoc] at he'
    have h := dist_triangle (D s) (A s (d s)) (A s (w s))
    simp only [dist_eq_norm] at h
    linarith only [h,ht',he']
  have hh (s : ℝ) := (hd s).sub (hw s)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn fun s _ => hh s)
    (fun s _ => (hh s).hasDerivWithinAt) (δ := 0) (by simp [h₀]) hb 1 (right_mem_Icc.mpr zero_le_one)
  apply h.trans
  rw [sub_zero]
  unfold gronwallBound
  split <;> exact le_of_eq (by ring)

theorem tolerance (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ gronwallBound 0 K (ε * exp (K+1)) 1 ≤ c := by
  have hh : Continuous (fun r => gronwallBound 0 K (r * exp (K+1)) 1) :=
    (gronwallBound_continuous_ε 0 K 1).comp (continuous_id.mul continuous_const)
  have h₀ : gronwallBound 0 K (0 * exp (K+1)) 1 < c := by
    rw [zero_mul,gronwallBound_ε0_δ0]
    exact hc
  have he : ∀ᶠ ε in 𝓝 (0:ℝ), gronwallBound 0 K (ε * exp (K+1)) 1 < c :=
    hh.continuousAt.eventually (gt_mem_nhds h₀)
  have ht : ∀ᶠ ε in 𝓝 (0:ℝ), ε < 1 := gt_mem_nhds zero_lt_one
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,he',hc'⟩ := (hp.and
    ((ht.and he).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε,hε,he'.le,hc'.le⟩

assert_kernel_only growth
assert_kernel_only error
assert_kernel_only tolerance

end TetraStereo.Engine.RingSaddle.Passage.Census
end
