import TetraStereo.Engine.RingRotorRefSharpCompose
import TetraStereo.Engine.RingRotorRefGronwall

/-!
# Uniform order estimates and propagation of an inhomogeneous error
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Filter Asymptotics
open scoped Topology
open scoped Filter

namespace Sharp

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H K : X → X} {P : X →L[ℝ] X} {n : ℕ} {h : ℝ}

abbrev phaseBounds (X : Type) [NormedAddCommGroup X] (h : ℝ) :=
  (𝓝 (0 : X × X)) ×ˢ 𝓟 (Icc 0 h)

def track (hc : Complete F) (p : (X × X) × ℝ) := (hc.flow p.1 p.2).1

theorem track_linear (hc : Complete F) (hf : ContDiff ℝ 1 F) (hf0 : F 0 = 0)
    (h : ℝ) : track hc =O[phaseBounds X h] fun p => ‖p.1‖ := by
  obtain ⟨C,hC⟩ := hc.eventually_flow_norm_le hf hf0 h
  refine isBigO_iff.mpr ⟨C, eventually_prod_principal_iff.mpr ?_⟩
  filter_upwards [hC] with z hz
  intro t ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_fst_le _).trans (hz t ht)

theorem track_difference (hc : Complete F) (hg : Complete G)
    (hf : ContDiff ℝ 1 F) (hg' : ContDiff ℝ 1 G) (hf0 : F 0 = 0) (hg0 : G 0 = 0)
    (hfg : (fun x => F x - G x) =O[𝓝 0] fun x : X => ‖x‖^n) (h : ℝ) :
    (fun p => track hc p - track hg p) =O[phaseBounds X h] fun p => ‖p.1‖^n := by
  obtain ⟨C,hC⟩ := hc.flow_sub_uniform hg hf hg' hf0 hg0 hfg h
  refine isBigO_iff.mpr ⟨C, eventually_prod_principal_iff.mpr ?_⟩
  filter_upwards [hC] with z hz
  intro t ht
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)]
  exact (norm_fst_le (hc.flow z t - hg.flow z t)).trans (hz t ht)

omit [FiniteDimensional ℝ X] in
theorem propagate {E : X × X → ℝ → X × X} {R : (X × X) × ℝ → X}
    (hh : 0 ≤ h) (h0 : ∀ z, E z 0 = 0)
    (hd : ∀ z t, HasDerivAt (E z) ((E z t).2, P (E z t).1 + R (z,t)) t)
    (he : R =O[phaseBounds X h] fun p => ‖p.1‖^n) :
    (fun z => E z h) =O[𝓝 0] fun z => ‖z‖^n := by
  obtain ⟨C,hC,hb⟩ := he.exists_nonneg
  have eh := eventually_prod_principal_iff.mp hb.bound
  let L := max 1 ‖P‖
  refine isBigO_iff.mpr ⟨gronwallBound 0 L C h,?_⟩
  filter_upwards [eh] with z hz
  have e : 0 ≤ C * ‖z‖^n := mul_nonneg hC (pow_nonneg (norm_nonneg _) _)
  have bound (s : ℝ) (hs : s ∈ Ico 0 h) :
      ‖((E z s).2, P (E z s).1 + R (z,s))‖ ≤ L * ‖E z s‖ + C * ‖z‖^n := by
    have r := hz s (Ico_subset_Icc_self hs)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)] at r
    rw [Prod.norm_def,max_le_iff]
    constructor
    · apply le_add_of_le_of_nonneg _ e
      exact (norm_snd_le _).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · refine (norm_add_le _ _).trans (add_le_add ((P.le_opNorm _).trans ?_) r)
      exact mul_le_mul (le_max_right _ _) (norm_fst_le _) (norm_nonneg _)
        (le_trans zero_le_one (le_max_left _ _))
  have k := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn fun t _ => hd z t)
    (fun t _ => (hd z t).hasDerivWithinAt) (δ := 0) (by simp [h0]) bound h
    (right_mem_Icc.mpr hh)
  rw [sub_zero] at k
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)]
  apply k.trans
  unfold gronwallBound
  split <;> exact le_of_eq (by ring)

assert_kernel_only track_linear
assert_kernel_only track_difference
assert_kernel_only propagate

end Sharp
end TetraStereo.Engine.RingSaddle.Passage
end
