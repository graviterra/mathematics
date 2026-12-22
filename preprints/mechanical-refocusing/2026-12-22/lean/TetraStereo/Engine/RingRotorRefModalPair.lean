import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalNorm

/-! # Testing the linear discrepancy on its own eigenvectors -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

/-- Pairing with the terminal velocity of the impulse eliminates all
terms of the form S(h) y. -/
theorem projected_return (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (wf : Work F U) (f0 : F 0 = 0) (df : fderiv ℝ F 0 = P)
    (m : Motion P q p) (_q0 : q 0 = 0) (qh : q h = 0) (t : ℝ) (d : X) :
    ⟪p h,fderiv ℝ (posMap hc (h-t)) (0,0) (0,d)⟫_ℝ = -⟪q t,d⟫_ℝ := by
  obtain ⟨w,u,hw,hu,mw⟩ := linear_response P d
  rw [impulse hc af f0 df mw hw hu]
  have e := impulse_dual (derivative_symmetric wf af.contDiff df) mw hw
    (m.reverse h) (by simpa using qh) (h-t)
  simpa only [hu,sub_zero,sub_sub_cancel,inner_neg_left,neg_eq_iff_eq_neg] using e

theorem paired_small (af : AnalyticOnNhd ℝ F univ) (wf : Work F U)
    (c : Cubic F P A T N)
    (m : Motion P q p) (q0 : q 0 = 0) (_p0 : p 0 = x) (qh : q h = 0)
    {l : ℝ} (hl : l ≠ 0) {D : ℝ → X} (cd : Continuous D)
    (eq : ∀ s : ℝ, F (s • x) - G (s • x) = s • (l • x) + s^3 • D s)
    (hv : (fun s : ℝ => fderiv ℝ (posMap hc h) (s • x,0) (0,F (s • x) - G (s • x)))
      =o[𝓝 0] fun s => s^3) :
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
  change l⁻¹ * (⟪p h,(s^3)⁻¹ • J s (0,F (s • x) - G (s • x))⟫_ℝ -
    ⟪p h,J s (0,D s)⟫_ℝ) = ⟪p h,(s^2)⁻¹ • J s (0,x)⟫_ℝ
  rw [eq,show ((0:X),s • l • x + s^3 • D s) =
    s • l • ((0:X),x) + s^3 • ((0:X),D s) by simp [Prod.smul_mk,Prod.mk_add_mk]]
  simp only [map_add,map_smul,inner_add_right,real_inner_smul_right]
  field_simp
  ring

theorem paired_eigen (c : Cubic F P A T N) {B S : X →L[ℝ] X} {M : ℝ → X → X}
    (g : Cubic G H B S M)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (wf : Work F U) (wg : Work G V) (hh : 0 ≤ h)
    (hj : One 4 (posMap hc h) (posMap hg h))
    (m : Motion P q p) (q0 : q 0 = 0) (p0 : p 0 = x)
    {l : ℝ} (hl : l ≠ 0) (hx : P x - H x = l • x) :
    q h = 0 ∧ Tendsto (fun s : ℝ => ⟪p h,(s^2)⁻¹ •
      fderiv ℝ (posMap hc h) (s • x,0) (0,x)⟫_ℝ) (𝓝[≠] 0) (𝓝 0) := by
  have hq := initial_killed af ag wf wg c.still g.still hj.2 x
  rw [c.derivative af.contDiff,g.derivative ag.contDiff,hx,
    show ((0:X),l • x) = l • ((0:X),x) by simp [Prod.smul_mk],map_smul] at hq
  have hq' := (smul_eq_zero.mp hq).resolve_left hl
  have qh := (impulse hc af c.still (c.derivative af.contDiff) m q0 p0 h).symm.trans hq'
  refine ⟨qh, ?_⟩
  obtain ⟨w,u,w0,u0,mw⟩ := linear_response H x
  rw [hj.2.base,impulse hg ag g.still (g.derivative ag.contDiff) mw w0 u0] at hq'
  have hv := vertical_small af ag wf wg c.still g.still hj x
    (cubic_v c hc af hh m q0 p0 qh) (cubic_v g hg ag hh mw w0 u0 hq')
  apply paired_small af wf c m q0 p0 qh hl (D := fun s => M s x - N s x) _ _ hv
  · exact (g.regular.comp (continuous_id'.prodMk continuous_const)).sub
      (c.regular.comp (continuous_id'.prodMk continuous_const))
  · intro s
    rw [c.expands,g.expands,← hx,smul_sub,smul_sub]
    abel

assert_kernel_only projected_return
assert_kernel_only paired_small
assert_kernel_only paired_eigen
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
