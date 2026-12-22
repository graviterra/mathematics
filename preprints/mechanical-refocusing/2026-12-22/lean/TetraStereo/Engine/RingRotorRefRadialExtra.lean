import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRadial

/-!
# A sign-free measurement on two different eigenvectors

The resting launch and the measured displacement can follow distinct eigenmodes.
The output is a strictly positive scalar times a Hessian entry of the first
unmatched potential coefficient, with no sign assumption on that coefficient.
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

theorem cross_positive (hh : 0 < h) (a : Motion (fun x => w*x) q p) (p0 : p 0 = 1)
    (hm : Even m) {f : ℝ → ℝ} (cp : Continuous f) (f0 : f 0 = 1) :
    0 < ∫ t in (0:ℝ)..h, q (h-t)^2 * f t^m := by
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (a.position t).continuousAt
  have c : Continuous (fun t => q (h-t)^2 * f t^m) := by fun_prop
  apply intervalIntegral.integral_pos hh c.continuousOn
    (fun t _ => mul_nonneg (sq_nonneg _) (hm.pow_nonneg _))
  by_contra! bad
  have hz : (fun t => q (h-t)) =ᶠ[𝓝[Icc 0 h] 0] fun _ => 0 := by
    have pn := (cp.continuousAt (x := 0)).eventually_ne
      (show f 0 ≠ 0 by rw [f0]; exact one_ne_zero)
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


omit [FiniteDimensional ℝ X] in
theorem homogeneous_second (hd : ContDiff ℝ 1 (Function.uncurry D))
    (dh : ∀ (s : ℝ) x, D 0 (s • x) = s^(m+1) • D 0 x) (hp : 0 < m)
    (x z : X) (s : ℝ) :
    fderiv ℝ (D 0) (s • x) z = s^m • fderiv ℝ (D 0) x z := by
  by_cases hs : s = 0
  · have a := homogeneous_deriv hd dh z 0
    simpa [hs,zero_pow hp.ne'] using a
  have a := (Position.scaled_differentiable hd 0 (s • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s)
  simp only [Function.comp_def,dh] at a
  have b := (Position.scaled_differentiable hd 0 x).hasFDerivAt.const_smul (s^(m+1))
  have e := DFunLike.congr_fun (a.unique b) z
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    map_smul,pow_succ',mul_smul] at e
  simpa only [inv_smul_smul₀ hs] using congrArg (fun y : X => s⁻¹ • y) e

omit [FiniteDimensional ℝ X] in
theorem perpendicular_univ (z : X) (A T : X →L[ℝ] X) : z ∈ (quiet A T univ)ᗮ := by
  rintro d ⟨q,p,q0,p0,a,e⟩
  have v : ∀ t ∈ Icc (0:ℝ) 1, ContinuousLinearMap.id ℝ X (q t) = 0 := by
    intro t ht
    simpa only [ContinuousLinearMap.id_apply,abs_of_nonneg ht.1] using (e t (mem_univ _)).1
  have h := vanish_derivative zero_lt_one a.position v 0 (left_mem_Icc.mpr zero_le_one)
  rw [ContinuousLinearMap.id_apply,p0] at h
  simp [h]

/-- An exact response formula. S and C are the impulse and its derivative in the
output mode. R and B are the corresponding functions in the resting mode. -/
theorem cross_limit (r : Split F U A T) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (f0 : F 0 = 0) (g0 : G 0 = 0) (hn : h ≠ 0)
    (hm : Even m) (hp : 0 < m) (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ s x, F (s • x) - G (s • x) = s^(m+1) • D s x)
    (dh : ∀ (s : ℝ) x, D 0 (s • x) = s^(m+1) • D 0 x)
    (x z : X) (l w : ℝ) (ex : fderiv ℝ G 0 x = l • x)
    (ef : fderiv ℝ F 0 z = w • z) (eg : fderiv ℝ G 0 z = w • z)
    {S C R B : ℝ → ℝ}
    (a : Motion (fun y => w*y) S C) (S0 : S 0 = 0) (C0 : C 0 = 1)
    (b : Motion (fun y => l*y) R B) (R0 : R 0 = 0) (B0 : B 0 = 1) :
    let v := (S |h| • z,(-C |h|) • z)
    let I := ∫ t in (0:ℝ)..|h|, S (|h|-t)^2 * B t^m
    0 < I ∧ Tendsto (fun s : ℝ =>
      ⟪z,((s^m)⁻¹ • (fderiv ℝ (posMap r.complete |h|) (s • x,0) -
        fderiv ℝ (posMap hg |h|) (s • x,0))) v⟫_ℝ) (𝓝[≠] 0)
      (𝓝 (I * ⟪z,fderiv ℝ (D 0) x z⟫_ℝ)) := by
  intro v I
  refine ⟨cross_positive (abs_pos.mpr hn) a C0 hm
    (continuous_iff_continuousAt.mpr fun t => (b.velocity t).continuousAt) B0,?_⟩
  have c : (∫ t in (0:ℝ)..|h|, integrand r.complete hg D |h| z x v 0 t) =
      I * ⟪z,fderiv ℝ (D 0) x z⟫_ℝ := by
    unfold I
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t _
    have j : (fderiv ℝ (hg.atTime t) (0,0) v).1 = S (|h|-t) • z := by
      simpa only [sub_zero,v] using eigen_tangent hg ag g0 eg (a.reverse |h|) t
    simp only [integrand,zero_smul,zero_add,still hg ag.contDiff g0,j,
      eigen_rest hg ag g0 ex b R0 B0,map_smul,homogeneous_second hd dh hp,
      eigen_output r.complete af r.work f0 ef a S0 C0,real_inner_smul_right]
    ring
  have ct : Continuous (fun s => ∫ t in (0:ℝ)..|h|, integrand r.complete hg D |h| z x v s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := integrand r.complete hg D |h| z x v) (integrand_cont r.complete hg af ag hd |h| z x v) 0 |h|
  rw [← c]
  apply (ct.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact integral_eq r hg af ag g0 (mem_univ _) hn (perpendicular_univ z A T) hd
    (m := m) (by intro u y; simp [he]) (show s ≠ 0 from hs) x v

assert_kernel_only cross_positive
assert_kernel_only homogeneous_second
assert_kernel_only perpendicular_univ
assert_kernel_only cross_limit

end Radial

end TetraStereo.Engine.RingSaddle.Passage
end
