import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportVertical

/-!
# Darkness of every stationary direction of the first nonzero force discrepancy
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

theorem dark (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0)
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
  have v := vertical_all af ag a.work b.work c.still g.still hu hs x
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

theorem no_stationary (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (hu : AtRest (2*(j+1)+1+4) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hs : Strip (2*(j+1)+1+1) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hx : fderiv ℝ (posMap (splitField I e H hh).complete |h|) (0,0) (0,x) = 0)
    {l : ℝ} (hl : l ≠ 0) (hd : delta I e H K f P (j+1) 0 x = l • x) : x = 0 := by
  have a := dark he hf hh hp cn hn lo hu hs hx hl hd
  have b := dark hf he hp hh cn.symm hn
    (fun k hk i => (lo k hk i).symm) (fun k hk => (hu k hk).symm) hs.symm
    (by rw [← hs.base]; exact hx) (neg_ne_zero.mpr hl) (by rw [neg_smul,← hd,delta,delta,neg_sub])
  have hz : delta I e H K f P (j+1) 0 x = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪tail I e j 0 x - tail K f j 0 x,tail I e j 0 x - tail K f j 0 x⟫_ℝ = 0
    change ⟪tail I e j 0 x - tail K f j 0 x,delta I e H K f P (j+1) 0 x⟫_ℝ = 0
    rw [hd,real_inner_smul_right,inner_sub_left,tail_perp a,tail_perp b,sub_zero,mul_zero]
  exact (smul_eq_zero.mp (hd.symm.trans hz)).resolve_left hl

theorem zero_discrepancy (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (hu : AtRest (2*(j+1)+1+4) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hs : Strip (2*(j+1)+1+1) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (support : ∀ x, fderiv ℝ (posMap (splitField I e H hh).complete |h|) (0,0)
      (0,delta I e H K f P (j+1) 0 x) = 0) :
    ∀ x, delta I e H K f P (j+1) 0 x = 0 := by
  by_contra! ne
  obtain ⟨x,hx,l,hl,hd⟩ := delta_stationary he hf ne
  have e := support x
  rw [hd,show ((0:X),l • x) = l • ((0:X),x) by simp [Prod.smul_mk],map_smul] at e
  exact hx (no_stationary he hf hh hp cn hn lo hu hs ((smul_eq_zero.mp e).resolve_left hl)
    hl hd)

assert_kernel_only dark
assert_kernel_only no_stationary
assert_kernel_only zero_discrepancy

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
