import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportProfiles

/-!
# A resting launch in the impulse kernel tests every transverse component
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal
namespace Extended

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n j : ℕ}
    {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

omit [FiniteDimensional ℝ X] in
theorem limit_vertical {Q : X × X → X} {D : ℝ → X} (hq : ContDiff ℝ ∞ Q)
    (dc : Continuous D) (x : X)
    (hv : (fun s : ℝ => fderiv ℝ Q (s • x,0) (0,s^j • D s))
      =o[𝓝 0] fun s => s^(j+2)) : fderiv ℝ Q (0,0) (0,D 0) = 0 := by
  have da := (contDiff_infty_iff_fderiv.mp hq).2.continuous
  have e : Continuous (fun s : ℝ => fderiv ℝ Q (s • x,0) (0,D s)) := by fun_prop
  have ne := (hv.trans_isBigO (isLittleO_pow_pow (by omega : j < j+2)).isBigO).mono
    (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have ct := (e.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  rw [zero_smul] at ct
  refine tendsto_nhds_unique ct (ne.tendsto_inv_smul_nhds_zero.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [show ((0:X),s^j • D s) = s^j • ((0:X),D s) by simp [Prod.smul_mk],map_smul,
    inv_smul_smul₀ (pow_ne_zero _ (show s ≠ 0 from hs))]

theorem invariant (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (hu : AtRest (2*(j+1)+1+4) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hs : Strip (2*(j+1)+1+1) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hx : fderiv ℝ (posMap (splitField I e H hh).complete |h|) (0,0) (0,x) = 0)
    : fderiv ℝ (posMap (splitField I e H hh).complete |h|) (0,0)
      (0,delta I e H K f P (j+1) 0 x) = 0 := by
  have a := splitField I e H hh
  have b := splitField K f P hp
  have af := mixed_analytic (Finset.univ.sigma I) (fun i => e i.1 i.2) H
  have ag := mixed_analytic (Finset.univ.sigma K) (fun i => f i.1 i.2) P
  have c := mixed_cubic (Finset.univ.sigma I) (fun i => e i.1 i.2) H
  have g := mixed_cubic (Finset.univ.sigma K) (fun i => f i.1 i.2) P
  obtain ⟨q,p,q0,p0,mq⟩ := linear_response (near I e H) x
  have qh := (impulse a.complete af c.still (c.derivative a.regular) mq q0 p0 |h|).symm.trans hx
  have mg : Motion (near K f P) q p := cn ▸ mq
  have d := Multi.isBigO he hf cn j (fun i k hk => lo k hk i)
  rw [show 2*j+3 = 2*(j+1)+1 by omega] at d
  have v := vertical_all af ag a.work b.work c.still g.still hu hs x
    (cubic_v c a.complete af (abs_nonneg h) mq q0 p0 qh)
    (cubic_v g b.complete ag (abs_nonneg h) mg q0 p0 qh)
    (abs_nonneg h) (by omega) d
  apply limit_vertical (j := 2*(j+1)+1) (D := fun s => delta I e H K f P (j+1) s x)
    (posMap_analytic a.complete af _).contDiff
    ((delta_smooth I e H K f P _).continuous.comp (continuous_id'.prodMk continuous_const)) x
  exact v.congr_left fun s => by rw [← Modal.remainder he hf cn j lo]; rfl

assert_kernel_only limit_vertical
assert_kernel_only invariant

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
