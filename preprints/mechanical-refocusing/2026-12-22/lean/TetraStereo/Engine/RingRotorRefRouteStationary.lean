import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteReversal

/-!
# Stationary rays force all active detectors to vanish
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n j : ℕ}
    {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

theorem paired_high (af : AnalyticOnNhd ℝ F univ) (wf : Work F U)
    (c : Cubic F P A T N)
    (m : Motion P q p) (q0 : q 0 = 0) (_p0 : p 0 = x) (qh : q h = 0)
    {l : ℝ} (hl : l ≠ 0) {D : ℝ → X} (cd : Continuous D)
    (eq : ∀ s : ℝ, F (s • x) - G (s • x) = s^j • (l • x) + s^(j+2) • D s)
    (hv : (fun s : ℝ => fderiv ℝ (posMap hc h) (s • x,0) (0,F (s • x) - G (s • x)))
      =o[𝓝 0] fun s => s^(j+2)) :
    Tendsto (fun s : ℝ => ⟪p h,(s^2)⁻¹ • fderiv ℝ (posMap hc h) (s • x,0) (0,x)⟫_ℝ)
      (𝓝[≠] 0) (𝓝 0) := by
  let J := fun s : ℝ => fderiv ℝ (posMap hc h) (s • x,0)
  have cj : Continuous J := (show ContDiff ℝ 1 (posMap hc h)
    from (posMap_analytic hc af h).contDiff).continuous_fderiv one_ne_zero |>.comp
    (show Continuous (fun s : ℝ => (s • x,(0:X))) by fun_prop)
  have ct : Continuous (fun s => ⟪p h,J s (0,D s)⟫_ℝ) := by fun_prop
  have h0 : ⟪p h,J 0 (0,D 0)⟫_ℝ = 0 := by
    simpa only [J,sub_zero,zero_smul,q0,inner_zero_left,neg_zero] using
      projected_return hc af wf c.still (c.derivative af.contDiff) m q0 qh 0 (D 0)
  have b := ((innerSL ℝ (p h)).continuous.tendsto 0).comp
    ((hv.mono (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).tendsto_inv_smul_nhds_zero)
  have u := (b.sub (ct.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto).const_mul l⁻¹
  rw [map_zero,h0,sub_zero,mul_zero] at u
  apply u.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  change l⁻¹ * (⟪p h,(s^(j+2))⁻¹ • J s (0,F (s • x) - G (s • x))⟫_ℝ -
    ⟪p h,J s (0,D s)⟫_ℝ) = ⟪p h,(s^2)⁻¹ • J s (0,x)⟫_ℝ
  rw [eq,show ((0:X),s^j • l • x + s^(j+2) • D s) =
    s^j • l • ((0:X),x) + s^(j+2) • ((0:X),D s) by simp [Prod.smul_mk,Prod.mk_add_mk]]
  simp only [map_add,map_smul,inner_add_right,real_inner_smul_right]
  rw [pow_add]
  field_simp
  ring

theorem stationary_dark (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0) (hj : j < 2)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (hu : AtRest (2*(j+1)+1+4) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hs : Strip (2*(j+1)+1+1) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hx : fderiv ℝ (posMap (splitField I e H hh).complete |h|) (0,0) (0,x) = 0)
    {l : ℝ} (hl : l ≠ 0) (hd : delta I e H K f P (j+1) 0 x = l • x) : det I e x = 0 := by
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
  have v := vertical_small_high af ag a.work b.work c.still g.still hu hs x
    (cubic_v c a.complete af (abs_nonneg h) mq q0 p0 qh)
    (cubic_v g b.complete ag (abs_nonneg h) mg q0 p0 qh)
    (abs_nonneg h) (by omega) d
  have cd : Continuous (fun s => delta I e H K f P (j+1+1) s x) :=
    (delta_smooth I e H K f P _).continuous.comp (continuous_id'.prodMk continuous_const)
  have small := paired_high (F := field I e H) (G := field K f P) af a.work c mq q0 p0 qh hl cd (fun s => by
    rw [Modal.remainder he hf cn j lo,delta_step,hd,smul_add,
      smul_smul _ _ (delta _ _ _ _ _ _ _ _ _),← pow_add]) v
  obtain ⟨w,u,w0,u0,mw⟩ := linear_response (H + det I e) x
  refine quiet_dark (mem_singleton h) hn ⟨w,u,w0,u0,mw,?_⟩
  intro t ht
  rw [mem_singleton_iff] at ht
  subst t
  apply c.undetected mq q0 mw w0 (u0.trans p0.symm) (abs_nonneg h) qh
  have rem (s : ℝ) (y : X) :
      field I e H (s • y) - near I e H (s • y) = s^3 • tail I e 0 s y := by
    rw [layer_init,layer,map_smul,smul_add,add_sub_cancel_left,smul_smul,pow_succ' s 2]
  exact probe_dark he (abs_pos.mpr hn) mq q0
    (probe a af c.still (c.derivative a.regular) hn mq q0 p0 qh
      (D := tail I e 0) (layer_smooth I e H 1) rem small)

theorem stationary_zero (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0) (hj : j < 2)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (hu : AtRest (2*(j+1)+1+4) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hs : Strip (2*(j+1)+1+1) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hx : fderiv ℝ (posMap (splitField I e H hh).complete |h|) (0,0) (0,x) = 0)
    {l : ℝ} (hl : l ≠ 0) (hd : delta I e H K f P (j+1) 0 x = l • x) : x = 0 := by
  have a := stationary_dark he hf hh hp cn hn hj lo hu hs hx hl hd
  have b := stationary_dark hf he hp hh cn.symm hn hj
    (fun k hk i => (lo k hk i).symm) (fun k hk => (hu k hk).symm) hs.symm
    (by rw [← hs.base]; exact hx) (neg_ne_zero.mpr hl) (by rw [neg_smul,← hd,delta,delta,neg_sub])
  have hz : delta I e H K f P (j+1) 0 x = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪tail I e j 0 x - tail K f j 0 x,tail I e j 0 x - tail K f j 0 x⟫_ℝ = 0
    change ⟪tail I e j 0 x - tail K f j 0 x,delta I e H K f P (j+1) 0 x⟫_ℝ = 0
    rw [hd,real_inner_smul_right,inner_sub_left,tail_perp a,tail_perp b,sub_zero,mul_zero]
  exact (smul_eq_zero.mp (hd.symm.trans hz)).resolve_left hl

assert_kernel_only paired_high
assert_kernel_only stationary_dark
assert_kernel_only stationary_zero

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
