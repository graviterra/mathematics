import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeFlux

/-!
# The spherical mean inequality by integration on rays
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace ContDiff



variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : X → X} {V : X → ℝ} {τ E : ℝ}
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- A nonpositive trace everywhere forces a nonpositive mean on each sphere. -/
theorem angular_of_divergence [Nontrivial X] {f : X → ℝ} {G : X → X}
    (h0 : f 0 = 0) (hg : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (d : ContDiff ℝ 1 G) (tr : ∀ x, LinearMap.trace ℝ X (fderiv ℝ G x).toLinearMap ≤ 0)
    (r : ℝ) (hr : 0 < r) : angular f r ≤ 0 := by
  let k := fun (t : ℝ) (u : Metric.sphere (0:X) 1) => ⟪(u:X),G (t • (u:X))⟫_ℝ
  have c := d.continuous
  have kc : Continuous (Function.uncurry k) := by unfold Function.uncurry k; fun_prop
  have ki : Integrable (Function.uncurry k)
      ((volume.restrict (uIoc 0 r)).prod (volume : Measure X).toSphere) := by
    have i := kc.continuousOn.integrableOn_compact
      (μ := volume.prod (volume : Measure X).toSphere) (isCompact_Icc (a:=(0:ℝ)) (b:=r) |>.prod isCompact_univ)
    have j := i.mono_set (Set.prod_mono Ioc_subset_Icc_self (Set.Subset.refl _))
    rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at j
    rw [uIoc_of_le hr.le]
    exact j
  have ray (u : Metric.sphere (0:X) 1) : f (r • (u:X)) = ∫ t in (0:ℝ)..r, k t u := by
    have p (t : ℝ) : HasDerivAt (fun s : ℝ => s • (u:X)) (u:X) t := by
      simpa using (hasDerivAt_id' t).smul_const (u:X)
    have q (t : ℝ) : HasDerivAt (fun s : ℝ => f (s • (u:X))) (k t u) t := by
      unfold k
      rw [real_inner_comm]
      exact (hg _).comp_hasDerivAt t (p t)
    have cd : Continuous (fun t => k t u) := by unfold k; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => q t) (cd.intervalIntegrable _ _)]
    simp [h0]
  unfold angular
  simp_rw [ray]
  rw [← intervalIntegral_integral_swap ki,intervalIntegral.integral_of_le hr.le]
  apply setIntegral_nonpos measurableSet_Ioc
  intro t ht
  have z := flux_nonpos d tr t ht.1
  unfold angular at z
  simp_rw [real_inner_smul_left,integral_const_mul] at z
  exact nonpos_of_mul_nonpos_right z ht.1

assert_kernel_only angular_of_divergence



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
