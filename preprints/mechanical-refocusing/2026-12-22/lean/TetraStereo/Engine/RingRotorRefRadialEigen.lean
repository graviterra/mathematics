import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRadialIntegral

/-!
Differentiating a change of force at a variable switching time.
-/
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology ContDiff PositionCLM
open Endpoint Refocus

namespace Radial

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {h t s : ℝ} {hc : Complete F} {hg : Complete G}
  {x z : X} {y v : X × X} {m : ℕ} {A T : X →L[ℝ] X} {D : ℝ → X → X}


variable {w : ℝ} {q p : ℝ → ℝ}

omit [FiniteDimensional ℝ X] in
theorem eigen_motion {A : X →L[ℝ] X} (ef : A z = w • z)
    (a : Motion (fun x => w*x) q p) :
    Motion A (fun t => q t • z) (fun t => p t • z) := by
  refine ⟨fun t => (a.position t).smul_const z,fun t => ?_⟩
  rw [map_smul,ef,smul_comm,smul_smul]
  exact (a.velocity t).smul_const z

theorem eigen_tangent (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (f0 : F 0 = 0) (ef : fderiv ℝ F 0 z = w • z)
    (a : Motion (fun x => w*x) q p) (t : ℝ) :
    (fderiv ℝ (hc.atTime t) (0,0) (q 0 • z,p 0 • z)).1 = q t • z := by
  have hf : ContDiff ℝ 1 F := af.contDiff
  have hv := (Census.linearization hc hf (0,0)).1
  let y := (q 0 • z,p 0 • z)
  let W := fun t => Census.jacobian hc (0,0) t y
  have hw : Motion (fderiv ℝ F 0) (fun t => (W t).1) (fun t => (W t).2) := by
    refine ⟨hv.velocity hf _,fun u => ?_⟩
    have he := hv.acceleration hf y u
    rw [show hc.flow (0,0) u = (0,0) from still hc hf f0 u] at he
    exact he
  exact (hw.unique (fderiv ℝ F 0).contDiff (eigen_motion ef a)
    (by simp [W,y,hv.start]) (by simp [W,y,hv.start]) t).1

theorem eigen_rest (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (f0 : F 0 = 0) (ef : fderiv ℝ F 0 z = w • z)
    (a : Motion (fun x => w*x) q p) (q0 : q 0 = 0) (p0 : p 0 = 1) (t : ℝ) :
    ray hc z 0 t = p t • z := by
  have b : Motion (fun x => w*x) p (fun t => w*q t) :=
    ⟨a.velocity,fun u => (a.position u).const_mul w⟩
  have e := eigen_tangent hc af f0 ef b t
  simp only [q0,p0,one_smul,mul_zero,zero_smul] at e
  have f := (hc.analytic_atTime af t (0,0) (mem_univ _)).differentiableAt.hasFDerivAt
  rw [ray_zero]
  exact (DFunLike.congr_fun f.fst.fderiv (z,0)).trans e

theorem eigen_output (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hu : Work F U) (f0 : F 0 = 0) (ef : fderiv ℝ F 0 z = w • z)
    (a : Motion (fun x => w*x) q p) (q0 : q 0 = 0) (p0 : p 0 = 1) (t : ℝ) (x : X) :
    ⟪z,fderiv ℝ (posMap hc t) (0,0) (0,x)⟫_ℝ = q t * ⟪z,x⟫_ℝ := by
  let P := fderiv ℝ F 0
  obtain ⟨u,v,hu₀,hv₀,m⟩ := linear_response P x
  have b := eigen_motion ef a
  have e := impulse_dual (derivative_symmetric hu af.contDiff rfl)
    m hu₀ b (by simp [q0]) t
  simp only [p0,one_smul,hv₀,real_inner_smul_left] at e
  have d := divided_linear hc af f0 m hu₀ rfl t
  rw [divided_zero,hv₀] at d
  have f := (hc.analytic_atTime af t (0,0) (mem_univ _)).differentiableAt.hasFDerivAt
  have h : fderiv ℝ (posMap hc t) (0,0) (0,x) = u t :=
    (DFunLike.congr_fun f.fst.fderiv (0,x)).trans d
  rw [h,e]

omit [FiniteDimensional ℝ X] in
theorem homogeneous_deriv (hd : ContDiff ℝ 1 (Function.uncurry D))
    (dh : ∀ (s : ℝ) x, D 0 (s • x) = s^(m+1) • D 0 x) (z : X) (s : ℝ) :
    fderiv ℝ (D 0) (s • z) z = (((m:ℝ)+1)*s^m) • D 0 z := by
  have e : HasDerivAt (fun u : ℝ => u • z) z s := by
    simpa using (hasDerivAt_id' s).smul_const z
  have a := (Position.scaled_differentiable hd 0 _).hasFDerivAt.comp_hasDerivAt s e
  simp only [Function.comp_def,dh] at a
  simpa using a.unique ((hasDerivAt_pow (m+1) s).smul_const (D 0 z))

theorem positive (hh : 0 < h) (a : Motion (fun x => w*x) q p) (p0 : p 0 = 1)
    (hm : Even m) :
    0 < ∫ t in (0:ℝ)..h, q (h-t)^2 * p t^m := by
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (a.position t).continuousAt
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (a.velocity t).continuousAt
  have c : Continuous (fun t => q (h-t)^2 * p t^m) := by fun_prop
  apply intervalIntegral.integral_pos hh c.continuousOn
    (fun t _ => mul_nonneg (sq_nonneg _) (hm.pow_nonneg _))
  by_contra! bad
  have hz : (fun t => q (h-t)) =ᶠ[𝓝[Icc 0 h] 0] fun _ => 0 := by
    have pn := (cp.continuousAt (x := 0)).eventually_ne
      (show p 0 ≠ 0 by rw [p0]; exact one_ne_zero)
    filter_upwards [self_mem_nhdsWithin,pn.filter_mono nhdsWithin_le_nhds] with t ht hp
    by_contra hn
    exact (bad t ht).not_gt (mul_pos (sq_pos_of_ne_zero hn)
      (lt_of_le_of_ne (hm.pow_nonneg _) (pow_ne_zero m hp).symm))
  have h0 : (0:ℝ) ∈ Icc 0 h := left_mem_Icc.mpr hh.le
  have e := hz.eq_of_nhdsWithin h0
  have b := a.reverse h
  have dp := ((hasDerivWithinAt_const _ _ (0:ℝ)).congr_of_eventuallyEq_of_mem hz h0)
  have d0 := ((b.position 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hh _ h0)).symm.trans
    (dp.derivWithin (uniqueDiffOn_Icc hh _ h0))
  have b0 : Motion (fun x => w*x) (fun _ => 0) (fun _ => 0) :=
    ⟨fun t => hasDerivAt_const t _,fun t => by rw [mul_zero]; exact hasDerivAt_const t _⟩
  have b1 := (b.unique (by fun_prop) b0 e d0 h).2
  simp [p0] at b1

assert_kernel_only eigen_motion
assert_kernel_only eigen_tangent
assert_kernel_only eigen_rest
assert_kernel_only eigen_output
assert_kernel_only homogeneous_deriv
assert_kernel_only positive

end Radial

end TetraStereo.Engine.RingSaddle.Passage
end

