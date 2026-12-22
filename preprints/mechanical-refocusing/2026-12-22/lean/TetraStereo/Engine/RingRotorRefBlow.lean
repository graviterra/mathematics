import TetraStereo.Engine.RingRotorRefBlowDifference
import Mathlib.Analysis.Normed.Operator.Asymptotics

/-!
# A varying test vector rules out an odd velocity response

The derivative is sampled on rays with a common position coordinate.
Only convergence of the test vector is assumed. Taking second differences
in operator norm before applying the test avoids differentiating it.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Asymptotics
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Q : X × X → X} {B : X × X → X →L[ℝ] X} {x u : X} {d : ℝ → X}

/-- The velocity derivative of a position observation. -/
def velocityDerivative (Q : X × X → X) (z : X × X) : X →L[ℝ] X :=
  (fderiv ℝ Q z).comp (ContinuousLinearMap.inr ℝ X X)

/-- The central ray gives the linear obstruction. The two additional
rays with opposite velocities isolate the pure velocity Hessian. -/
theorem shifted_velocity_test (hB : ContDiff ℝ 2 B)
    (hd : Tendsto d (𝓝[≠] 0) (𝓝 u))
    (ht : ∀ p : X, Tendsto (fun s : ℝ => (s^2)⁻¹ • B (s • x,s • p) (d s))
      (𝓝[≠] 0) (𝓝 0)) :
    B 0 u = 0 ∧ fderiv ℝ (fderiv ℝ B) 0 (0,u) (0,u) u = 0 := by
  have he : Continuous (fun z : (X →L[ℝ] X) × X => z.1 z.2) :=
    isBoundedBilinearMap_apply.continuous
  constructor
  · have hs : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hv : Tendsto (fun s : ℝ => (s • x,s • (0:X))) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hs.smul (tendsto_const_nhds (x := x))).prodMk_nhds
        (hs.smul (tendsto_const_nhds (x := (0:X))))
    have h := (he.tendsto (B 0,u)).comp (((hB.continuous.tendsto 0).comp hv).prodMk_nhds hd)
    apply tendsto_nhds_unique h
    have hl := (hs.pow 2).smul (ht 0)
    rw [smul_zero] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs'
    exact smul_inv_smul₀ (pow_ne_zero 2 (show s ≠ 0 from hs')) _
  · have h := shifted_second_limit hB (x,0) (0,u)
    apply tendsto_nhds_unique ((he.tendsto _).comp (h.prodMk_nhds hd))
    simpa only [Function.comp_def,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk,
      add_zero,zero_add,sub_zero,zero_sub,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,smul_add,smul_sub] using
      ((ht u).add (ht (-u))).sub ((ht 0).add (ht 0))

/-- After removing the two obstructions, the symmetric velocity derivative
at zero position has no term through quadratic order. -/
theorem symmetric_velocity_remainder (hB : ContDiff ℝ 2 B)
    (h₁ : B 0 u = 0) (h₃ : fderiv ℝ (fderiv ℝ B) 0 (0,u) (0,u) u = 0) :
    (fun s : ℝ => B (0,s • u) u + B (0,(-s) • u) u) =o[𝓝 0] fun s => s^2 := by
  have h := shifted_second_remainder hB 0 (0,u)
  have ha := ((ContinuousLinearMap.apply ℝ X u).isBigO_comp _ _).trans_isLittleO h
  simpa only [zero_add,zero_sub,smul_zero,smul_neg,Prod.smul_mk,Prod.neg_mk,neg_zero,
    ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,h₁,h₃,add_zero,
    sub_zero,neg_smul] using ha

private theorem velocity_ray_deriv (hQ : Differentiable ℝ Q) (u : X) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Q (0,t • u)) (velocityDerivative Q (0,s • u) u) s := by
  have h : HasDerivAt (fun t : ℝ => (0,t • u)) ((0:X),u) s := by
    simpa only [Prod.smul_mk,smul_zero,one_smul] using (hasDerivAt_id' s).smul_const ((0:X),u)
  exact (hQ _).hasFDerivAt.comp_hasDerivAt s h

/-- Three continuous derivatives suffice. The second position in the
odd difference has the opposite velocity and the same zero position. -/
theorem velocity_test_odd_of_contDiff (hQ : ContDiff ℝ 3 Q)
    (hd : Tendsto d (𝓝[≠] 0) (𝓝 u))
    (ht : ∀ p : X, Tendsto (fun s : ℝ =>
      (s^2)⁻¹ • velocityDerivative Q (s • x,s • p) (d s)) (𝓝[≠] 0) (𝓝 0)) :
    velocityDerivative Q 0 u = 0 ∧
    Tendsto (fun s : ℝ => (s^3)⁻¹ • (Q (0,s • u) - Q (0,(-s) • u)))
      (𝓝[≠] 0) (𝓝 0) := by
  have hB : ContDiff ℝ 2 (velocityDerivative Q) :=
    (hQ.fderiv_right (m := 2) (by norm_num)).clm_comp contDiff_const
  obtain ⟨h₁,h₃⟩ := shifted_velocity_test hB hd ht
  refine ⟨h₁,?_⟩
  let F (s : ℝ) := Q (0,s • u) - Q (0,(-s) • u)
  let D (s : ℝ) := velocityDerivative Q (0,s • u) u + velocityDerivative Q (0,(-s) • u) u
  have dF (s : ℝ) : HasDerivAt F (D s) s := by
    have dr := velocity_ray_deriv (hQ.differentiable (by decide))
    simpa only [F,D,smul_neg,neg_smul,map_neg,sub_neg_eq_add] using
      (dr u s).sub (dr (-u) s)
  have h := convex_univ.isLittleO_pow_succ_real (f := F) (f' := D) (n := 2)
    (mem_univ (0:ℝ)) (fun s _ => (dF s).hasDerivWithinAt)
    (by simpa only [nhdsWithin_univ,sub_zero] using symmetric_velocity_remainder hB h₁ h₃)
  have hF : F 0 = 0 := by simp [F]
  have hl : F =o[𝓝 0] fun s => s^3 := by
    simpa only [nhdsWithin_univ,hF,sub_zero] using h
  exact (hl.mono nhdsWithin_le_nhds).tendsto_inv_smul_nhds_zero

/-- Along the limiting velocity, an analytic observation has vanishing
linear response and odd part of order little-o of the cube. -/
theorem velocity_test_odd (hQ : AnalyticOnNhd ℝ Q univ)
    (hd : Tendsto d (𝓝[≠] 0) (𝓝 u))
    (ht : ∀ p : X, Tendsto (fun s : ℝ =>
      (s^2)⁻¹ • velocityDerivative Q (s • x,s • p) (d s)) (𝓝[≠] 0) (𝓝 0)) :
    velocityDerivative Q 0 u = 0 ∧
    Tendsto (fun s : ℝ => (s^3)⁻¹ • (Q (0,s • u) - Q (0,(-s) • u)))
      (𝓝[≠] 0) (𝓝 0) :=
  velocity_test_odd_of_contDiff hQ.contDiff hd ht

assert_kernel_only velocityDerivative
assert_kernel_only shifted_velocity_test
assert_kernel_only symmetric_velocity_remainder
assert_kernel_only velocity_test_odd_of_contDiff
assert_kernel_only velocity_test_odd

end TetraStereo.Engine.RingSaddle.Passage
end
