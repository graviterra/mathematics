import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeFlow
import Mathlib.Analysis.ODE.Gronwall

/-!
# Transfer of force contact to the full Newton flow

Joint continuity keeps both trajectories in a fixed ball on a compact
time interval. One Grönwall estimate controls their size and a second
controls their separation at the same order as the force discrepancy.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Complete

open Set Filter Asymptotics Metric Real
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G : X → X} {n : ℕ} {h : ℝ}

omit [FiniteDimensional ℝ X] in
theorem flow_zero (hc : Complete F) (hf : ContDiff ℝ 1 F) (hf0 : F 0 = 0) (t : ℝ) :
    hc.flow 0 t = 0 := by
  have hz : Motion F (fun _ => 0) (fun _ => 0) :=
    ⟨fun s => hasDerivAt_const s 0, fun s => by rw [hf0]; exact hasDerivAt_const s 0⟩
  exact hc.actual hf hz t

theorem eventually_flow (hc : Complete F) (hf : ContDiff ℝ 1 F) (hf0 : F 0 = 0)
    (h : ℝ) {P : X × X → Prop} (hp : ∀ᶠ z in 𝓝 0, P z) :
    ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc 0 h, P (hc.flow z t) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
  intro t _
  have he : Continuous (fun p : (X × X) × ℝ => hc.flow p.1 p.2) :=
    (hc.continuous hf).comp (continuous_snd.prodMk continuous_fst)
  have ht := he.tendsto (0,t)
  simp only [hc.flow_zero hf hf0] at ht
  exact ht.eventually hp

private theorem field_ball (hf : ContDiff ℝ 1 F) :
    ∃ K : NNReal, LipschitzOnWith K (Flight.field F) (closedBall 0 1) := by
  have h : ContDiff ℝ 1 (Flight.field F) := contDiff_snd.prodMk (hf.comp contDiff_fst)
  exact LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 1) h.locallyLipschitz.locallyLipschitzOn

/-- The growth factor is independent of the launch and time in the interval. -/
theorem eventually_flow_norm_le (hc : Complete F) (hf : ContDiff ℝ 1 F) (hf0 : F 0 = 0)
    (h : ℝ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc 0 h, ‖hc.flow z t‖ ≤ C * ‖z‖ := by
  obtain ⟨K,hK⟩ := field_ball hf
  refine ⟨exp (K * h), ?_⟩
  filter_upwards [hc.eventually_flow hf hf0 h
    (P := fun p => p ∈ closedBall 0 1) (closedBall_mem_nhds _ zero_lt_one)] with z hz
  intro t ht
  have hb (s : ℝ) (hs : s ∈ Ico 0 h) :
      ‖Flight.field F (hc.flow z s)‖ ≤ (K:ℝ) * ‖hc.flow z s‖ + 0 := by
    have h0 : Flight.field F 0 = 0 := by simp [Flight.field,hf0]
    simpa only [h0,dist_zero_right,add_zero] using
      hK.dist_le_mul _ (hz s (Ico_subset_Icc_self hs)) _ (mem_closedBall_self zero_le_one)
  have he := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn fun s _ => hc.solves z s)
    (fun s _ => (hc.solves z s).hasDerivWithinAt) le_rfl hb t ht
  rw [gronwallBound_ε0,sub_zero,hc.start,mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) (norm_nonneg _))

/-- A single constant works on the whole interval, including its endpoints. -/
theorem flow_sub_uniform (hc : Complete F) (hg : Complete G)
    (hf : ContDiff ℝ 1 F) (hg' : ContDiff ℝ 1 G) (hf0 : F 0 = 0) (hg0 : G 0 = 0)
    (hfg : (fun x => F x - G x) =O[𝓝 0] fun x : X => ‖x‖^n) (h : ℝ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc 0 h,
      ‖hc.flow z t - hg.flow z t‖ ≤ C * ‖z‖^n := by
  obtain ⟨K,hK⟩ := field_ball hg'
  obtain ⟨B,hB⟩ := hc.eventually_flow_norm_le hf hf0 h
  obtain ⟨A,hA,ha⟩ := hfg.exists_nonneg
  have hd : ∀ᶠ p : X × X in 𝓝 0,
      dist (Flight.field F p) (Flight.field G p) ≤ A * ‖p.1‖^n := by
    filter_upwards [(continuous_fst.tendsto (0 : X × X)).eventually ha.bound] with p hp
    rw [Prod.dist_eq]
    simpa only [Flight.field,dist_self,max_eq_right (norm_nonneg _),dist_eq_norm,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)] using hp
  have hball : ∀ᶠ p : X × X in 𝓝 0, p ∈ closedBall 0 1 := closedBall_mem_nhds _ zero_lt_one
  refine ⟨gronwallBound 0 K (A * B^n) h, ?_⟩
  filter_upwards [hB,hc.eventually_flow hf hf0 h hd,hc.eventually_flow hf hf0 h hball,
    hg.eventually_flow hg' hg0 h hball] with z hz dz fz gz
  intro t ht
  have hb (s : ℝ) (hs : s ∈ Ico 0 h) :
      dist (Flight.field F (hc.flow z s)) (Flight.field G (hc.flow z s)) ≤
        A * B^n * ‖z‖^n := by
    have hu := Ico_subset_Icc_self hs
    rw [mul_assoc,← mul_pow]
    exact (dz s hu).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le _).trans (hz s hu)) n) hA)
  have he := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => Flight.field G)
    (s := fun _ => closedBall 0 1) (fun _ _ => hK)
    (HasDerivAt.continuousOn fun s _ => hc.solves z s)
    (fun s _ => (hc.solves z s).hasDerivWithinAt) hb
    (fun s hs => fz s (Ico_subset_Icc_self hs))
    (HasDerivAt.continuousOn fun s _ => hg.solves z s)
    (fun s _ => (hg.solves z s).hasDerivWithinAt)
    (εg := 0) (fun _ _ => le_of_eq (dist_self _))
    (fun s hs => gz s (Ico_subset_Icc_self hs))
    (δ := 0) (by simp [start]) t ht
  rw [dist_eq_norm,add_zero,sub_zero] at he
  have hp : 0 ≤ A * B^n * ‖z‖^n := by
    rw [mul_assoc,← mul_pow]
    exact mul_nonneg hA (pow_nonneg ((norm_nonneg _).trans (hz t ht)) n)
  apply he.trans
  apply (gronwallBound_mono le_rfl hp K.coe_nonneg ht.2).trans
  unfold gronwallBound
  split <;> exact le_of_eq (by ring)

theorem atTime_sub_isBigO (hc : Complete F) (hg : Complete G)
    (hf : ContDiff ℝ 1 F) (hg' : ContDiff ℝ 1 G) (hf0 : F 0 = 0) (hg0 : G 0 = 0)
    (hfg : (fun x => F x - G x) =O[𝓝 0] fun x : X => ‖x‖^n) (hh : 0 ≤ h) :
    (fun z => hc.atTime h z - hg.atTime h z) =O[𝓝 0] fun z : X × X => ‖z‖^n := by
  obtain ⟨C,hC⟩ := hc.flow_sub_uniform hg hf hg' hf0 hg0 hfg h
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC] with z hz
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)]
  exact hz h (right_mem_Icc.mpr hh)

assert_kernel_only flow_zero
assert_kernel_only eventually_flow
assert_kernel_only eventually_flow_norm_le
assert_kernel_only flow_sub_uniform
assert_kernel_only atTime_sub_isBigO

end TetraStereo.Engine.RingSaddle.Passage.Complete
end
