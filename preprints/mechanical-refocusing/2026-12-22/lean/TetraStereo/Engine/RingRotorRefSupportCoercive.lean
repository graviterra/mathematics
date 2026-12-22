import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportKinetic

/-!
# The displacement bound for a complete antipodal flow
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter Census
open scoped Topology InnerProductSpace ContDiff



variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F : X → X} {V : X → ℝ} {τ : ℝ}

omit [FiniteDimensional ℝ X] in
theorem displacement {q p : ℝ → X} (m : Motion F q p)
    (ht : 0 < τ) (e : q τ = -q 0) :
    4*‖q 0‖^2 ≤ τ * ∫ t in (0:ℝ)..τ, ‖p t‖^2 := by
  let x := q 0
  have c : Continuous p := continuous_iff_continuousAt.mpr (fun t => (m.velocity t).continuousAt)
  have a : Continuous (fun t => ‖p t‖^2) := c.norm.pow _
  have b : Continuous (fun t => ⟪p t,x⟫_ℝ) := c.inner continuous_const
  have d (t : ℝ) : HasDerivAt (fun t => ⟪q t,x⟫_ℝ) ⟪p t,x⟫_ℝ t := by
    simpa using (m.position t).inner ℝ (hasDerivAt_const t x)
  have it := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (b.intervalIntegrable 0 τ)
  rw [e,inner_neg_left] at it
  change _ = -⟪x,x⟫_ℝ - ⟪x,x⟫_ℝ at it
  rw [real_inner_self_eq_norm_sq] at it
  let r := fun t => τ^2 * ‖p t‖^2
  let s := fun t => (4*τ)*⟪p t,x⟫_ℝ
  have cr : Continuous r := continuous_const.mul a
  have cs : Continuous s := continuous_const.mul b
  have hi : 0 ≤ ∫ t in (0:ℝ)..τ, (r t + s t) + 4*‖x‖^2 := by
    apply intervalIntegral.integral_nonneg_of_forall ht.le
    intro t
    have g := sq_nonneg ‖τ • p t + (2:ℝ) • x‖
    rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs,sq_abs,real_inner_smul_right,real_inner_smul_left] at g
    unfold r s
    linarith
  have cadd : Continuous (fun t => r t + s t) := cr.add cs
  rw [intervalIntegral.integral_add (cadd.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_add (cr.intervalIntegrable _ _) (cs.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  unfold r s at hi
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,it] at hi
  change 4*‖x‖^2 ≤ _
  apply le_of_mul_le_mul_left _ ht
  linarith only [hi]

theorem coercive (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ) (x : X) :
    4*‖x‖^2 ≤ τ^2 * V x := by
  have z := displacement (hc.run (x,0)) ht (by rw [hc.start]; exact congrArg Prod.fst (congrFun he _))
  rw [hc.start,kinetic_identity hc hf hw v0 he] at z
  simpa [kinetic,pow_two,mul_assoc] using z

assert_kernel_only displacement
assert_kernel_only coercive



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
