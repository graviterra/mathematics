import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalReturn

/-! # The velocity difference has vanishing cubic coefficient along a refocusing ray -/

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

omit [FiniteDimensional ℝ X] in
theorem pairing {a b : ℝ → X} (ha : a =o[𝓝 0] fun s => s^5)
    (hb : b =O[𝓝 0] fun s => s) :
    (fun s => ⟪b s,a s⟫_ℝ) =o[𝓝 0] fun s => s^6 := by
  have c := hb.norm_left.mul_isLittleO ha.norm_left
  simp_rw [pow_succ' _ 5]
  exact IsBigO.trans_isLittleO (IsBigO.of_norm_le (fun s => norm_inner_le_norm _ _)) c

theorem norm_identity (hc : Complete F) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (wf : Work F U) (wg : Work G V) (h : ℝ) (x : X) :
    let v := hc.atTime h (x,0)
    let u := hg.atTime h (x,0)
    let D := fderiv ℝ (posMap hc h) (x,0) - fderiv ℝ (posMap hg h) (x,0)
    ‖v.2-u.2‖^2 =
      ⟪F x-G x,fderiv ℝ (posMap hc h) (rev v) (0,v.2) -
        fderiv ℝ (posMap hg h) (rev u) (0,u.2)⟫_ℝ +
      ⟪v.2,D (0,G x)⟫_ℝ - ⟪u.2,D (0,F x)⟫_ℝ := by
  dsimp only
  rw [inner_sub_left (F x) (G x)]
  simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,dual hc af wf,
    dual hg ag wg,ContinuousLinearMap.sub_apply,velocity hc af,velocity hg ag]
  simp only [real_inner_comm]
  ring

theorem velocity_small (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (wf : Work F U) (wg : Work G V) (f0 : F 0 = 0) (g0 : G 0 = 0)
    (hj : One 4 (posMap hc h) (posMap hg h)) (x : X)
    (hv : (fun s : ℝ => (hc.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3)
    (hu : (fun s : ℝ => (hg.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3) :
    (fun s : ℝ => (hc.atTime h (s • x,0)).2 - (hg.atTime h (s • x,0)).2)
      =o[𝓝 0] fun s => s^3 := by
  have a := zero_linear (af 0 (mem_univ _)).differentiableAt f0 x
  have b := zero_linear (ag 0 (mem_univ _)).differentiableAt g0 x
  have c {u : ℝ → X} := one_action (a := u) (posMap_analytic hc af h).contDiff
    (posMap_analytic hg ag h).contDiff hj.2
  have d := pairing (reversed_difference af ag f0 g0 hj x hv hu) (a.sub b)
  have ht := (isLittleO_pow_id (𝕜 := ℝ) (by decide : 1 < 3)).isBigO
  have e := pairing (c b x) (hv.trans ht)
  have f := pairing (c a x) (hu.trans ht)
  apply IsLittleO.of_norm_left
  apply IsLittleO.of_pow (n := 2) _ (by decide)
  exact ((d.add e).sub f).congr_left (fun s => (norm_identity hc hg af ag wf wg h (s • x)).symm)
    |>.congr_right fun s => (pow_mul s 3 2)

/-- This quantity uses only the first differential of the first position
map acting on the force difference. -/
theorem vertical_small (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (wf : Work F U) (wg : Work G V) (f0 : F 0 = 0) (g0 : G 0 = 0)
    (hj : One 4 (posMap hc h) (posMap hg h)) (x : X)
    (hv : (fun s : ℝ => (hc.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3)
    (hu : (fun s : ℝ => (hg.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3) :
    (fun s : ℝ => fderiv ℝ (posMap hc h) (s • x,0) (0,F (s • x) - G (s • x)))
      =o[𝓝 0] fun s => s^3 := by
  have a := velocity_small af ag wf wg f0 g0 hj x hv hu
  have b := zero_linear (ag 0 (mem_univ _)).differentiableAt g0 x
  have c := one_action (posMap_analytic hc af h).contDiff (posMap_analytic hg ag h).contDiff hj.2 b x
  refine (a.sub (c.trans_isBigO (isLittleO_pow_pow (by decide : 3 < 5)).isBigO)).congr_left ?_
  intro s
  rw [show ((0:X),F (s • x)-G (s • x)) = ((0:X),F (s • x)) - (0,G (s • x)) by simp,
    map_sub,ContinuousLinearMap.sub_apply,velocity hc af,velocity hg ag]
  abel

assert_kernel_only norm_identity
assert_kernel_only velocity_small
assert_kernel_only vertical_small
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
