import TetraStereo.KernelOnly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TetraStereo.Engine.RingRotorRefRoutePeriod
import TetraStereo.Engine.RingRotorRefSigns
import TetraStereo.Engine.RingRotorCensusSpring

/-! # Odd period reduction for a complete C¹ Newton flow -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Period
open Filter Set Function Real Census
open scoped Topology NNReal InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F : X → X} {ν τ : ℝ} {n : ℕ}

theorem smooth (hc : Complete F) (hf : ContDiff ℝ 1 F) (t : ℝ) :
    ContDiff ℝ 1 (hc.atTime t) := by
  have h (y : X × X) : HasStrictFDerivAt (hc.atTime t) (fderiv ℝ (hc.atTime t) y) y :=
    (linearization hc hf y).2 t
  refine contDiff_one_iff_fderiv.mpr ⟨fun y => (h y).hasFDerivAt.differentiableAt,
    continuous_iff_continuousAt.mpr fun y => Metric.continuousAt_iff'.mpr ?_⟩
  intro ε he
  obtain ⟨s,hs,hl⟩ := (h y).approximates_deriv_on_nhds
    (c := ⟨ε/2,(half_pos he).le⟩) (Or.inr (half_pos he))
  filter_upwards [eventually_eventually_nhds.mpr hs] with z hz
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (((h z).hasFDerivAt.sub
    (fderiv ℝ (hc.atTime t) y).hasFDerivAt).le_of_lipschitzOn hz hl.lipschitzOnWith)
      (half_lt_self he)

theorem reduce (hc : Complete F) (hf : ContDiff ℝ 1 F) (h0 : F 0 = 0)
    (hn : Odd n) (he : hc.atTime τ = fun z => -z)
    (hd : fderiv ℝ (hc.atTime (2*(τ/n))) (0,0) = 1) :
    hc.atTime (2*(τ/n)) = id ∧ hc.atTime (τ/n) = fun z => -z := by
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by obtain ⟨j,rfl⟩ := hn; omega)
  have e : (hc.atTime (τ/n))^[n] = fun z => -z := by
    rw [hc.at_nat hf,mul_div_cancel₀ _ nz,he]
  have b : (hc.atTime (τ/n))^[2] = hc.atTime (2*(τ/n)) := by
    rw [hc.at_nat hf,Nat.cast_ofNat]
  rw [← b]
  exact odd_reduction hn e (by rw [b]; exact smooth hc hf _)
    (x := (0,0)) (by rw [b]; exact still hc hf h0 _) (by rw [b]; exact hd)

theorem projection (hc : Complete F) (hf : ContDiff ℝ 1 F) (h0 : F 0 = 0)
    (hν : ν ≠ 0) (z : X × X) (d : X)
    (hl : ∀ x, ⟪d,fderiv ℝ F 0 x⟫_ℝ = (-(ν^2)) * ⟪d,x⟫_ℝ) (t : ℝ) :
    let W := fderiv ℝ (hc.atTime t) (0,0) z
    ⟪d,W.1⟫_ℝ = Spring.position ν ⟪d,z.1⟫_ℝ ⟪d,z.2⟫_ℝ t ∧
    ⟪d,W.2⟫_ℝ = Spring.velocity ν ⟪d,z.1⟫_ℝ ⟪d,z.2⟫_ℝ t := by
  have hv := (linearization hc hf (0,0)).1
  let W := fun t => jacobian hc (0,0) t z
  have hw : Motion (fderiv ℝ F 0) (fun t => (W t).1) (fun t => (W t).2) := by
    refine ⟨hv.velocity hf _,fun t => ?_⟩
    have e := hv.acceleration hf z t
    rw [show hc.flow (0,0) t = (0,0) from still hc hf h0 t] at e
    exact e
  have m : Motion (Spring.force ν) (fun t => ⟪d,(W t).1⟫_ℝ)
      (fun t => ⟪d,(W t).2⟫_ℝ) := Refocus.project_motion hw hl
  exact m.unique (Spring.smooth ν) (Spring.motion hν ⟪d,z.1⟫_ℝ ⟪d,z.2⟫_ℝ)
    (by simp [W,hv.start,Spring.position]) (by simp [W,hv.start,Spring.velocity]) t

/-- Every nonzero oscillatory left mode has odd half-period index. -/
theorem quantized (hc : Complete F) (hf : ContDiff ℝ 1 F) (h0 : F 0 = 0)
    (he : hc.atTime τ = fun z => -z) (ht : 0 < τ) (hν : 0 < ν)
    {d : X} (hd : d ≠ 0) (hl : ∀ x, ⟪d,fderiv ℝ F 0 x⟫_ℝ = (-(ν^2)) * ⟪d,x⟫_ℝ) :
    ∃ n : ℕ, Odd n ∧ ν*τ = n*π := by
  have p := (projection hc hf h0 hν.ne' (d,0) d hl τ).1
  have df : fderiv ℝ (hc.atTime τ) (0,0) = -(1 : X × X →L[ℝ] X × X) := by
    rw [he]
    exact (hasFDerivAt_id _).neg.fderiv
  simp [df,Spring.position] at p
  have e : cos (ν*τ) = -1 := by
    apply mul_left_cancel₀ (inner_self_ne_zero.mpr hd)
    simpa only [mul_neg_one,real_inner_self_eq_norm_sq] using p.symm
  obtain ⟨k,hk⟩ := Real.cos_eq_neg_one_iff.mp e
  have hk₀ : 0 ≤ k := by
    by_contra! hn
    have neg : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith only [hk,mul_pos hν ht, Real.pi_pos,
      mul_le_mul_of_nonneg_right neg Real.pi_pos.le]
  refine ⟨2*k.toNat+1,⟨_,rfl⟩,?_⟩
  rw [← hk]
  push_cast
  rw [show (k.toNat:ℝ) = k by exact_mod_cast Int.toNat_of_nonneg hk₀]
  ring

/-- The equilibrium variational equation returns in one linear period. -/
theorem tangent_return (hc : Complete F) (hf : ContDiff ℝ 1 F) (h0 : F 0 = 0)
    (hν : ν ≠ 0) (hl : ∀ x, fderiv ℝ F 0 x = (-(ν^2)) • x)
    (ht : ν*τ = 2*π) : fderiv ℝ (hc.atTime τ) (0,0) = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  have r (d : X) : ⟪d,(fderiv ℝ (hc.atTime τ) (0,0) z).1⟫_ℝ = ⟪d,z.1⟫_ℝ ∧
      ⟪d,(fderiv ℝ (hc.atTime τ) (0,0) z).2⟫_ℝ = ⟪d,z.2⟫_ℝ := by
    simpa [Spring.position,Spring.velocity,ht] using
      projection hc hf h0 hν z d (by intro x; rw [hl,real_inner_smul_right]) τ
  exact Prod.ext (ext_inner_left ℝ fun d => (r d).1) (ext_inner_left ℝ fun d => (r d).2)

/-- An isotropic odd linear frequency forces the shorter nonlinear antipodal
step. There are no analytic or amplitude restrictions. -/
theorem isotropic (hc : Complete F) (hf : ContDiff ℝ 1 F) (h0 : F 0 = 0)
    (hn : Odd n) (he : hc.atTime τ = fun z => -z)
    (ht : ν*τ = n*π) (hl : ∀ x, fderiv ℝ F 0 x = (-(ν^2)) • x) :
    hc.atTime (2*(τ/n)) = id ∧ hc.atTime (τ/n) = fun z => -z := by
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by obtain ⟨j,rfl⟩ := hn; omega)
  have hv : ν ≠ 0 := left_ne_zero_of_mul (ht.symm ▸ mul_ne_zero nz pi_ne_zero)
  apply reduce hc hf h0 hn he
  apply tangent_return hc hf h0 hv hl
  rw [mul_left_comm,← mul_div_assoc,ht,mul_div_cancel_left₀ _ nz]

/-- An antipodal time forces oddness of the acceleration. -/
theorem odd_force (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (he : hc.atTime τ = fun z => -z) (x : X) : F (-x) = -F x := by
  have e := (generated hc hf τ).intertwine ((smooth hc hf τ).differentiable one_ne_zero) (x,0)
  have d : fderiv ℝ (hc.atTime τ) (x,0) = -(1 : X × X →L[ℝ] X × X) := by
    rw [he]
    exact (hasFDerivAt_id _).neg.fderiv
  rw [d,he] at e
  exact congrArg Prod.snd e.symm

/-- The shorter antipodal step follows from isotropy alone, with no
a priori choice of the odd index or equilibrium assumption. -/
theorem minimal_step [Nontrivial X] (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (he : hc.atTime τ = fun z => -z) (ht : 0 < τ) (hν : 0 < ν)
    (hl : ∀ x, fderiv ℝ F 0 x = (-(ν^2)) • x) :
    (∃ n : ℕ, Odd n ∧ ν*τ = n*π) ∧
      hc.atTime (2*(π/ν)) = id ∧ hc.atTime (π/ν) = fun z => -z := by
  have hz := odd_force hc hf he 0
  rw [neg_zero] at hz
  haveI : IsAddTorsionFree X := .of_isTorsionFree ℝ _
  have h0 : F 0 = 0 := neg_eq_self.mp hz.symm
  obtain ⟨d,hd⟩ := exists_ne (0:X)
  obtain ⟨n,hn,eq⟩ := quantized hc hf h0 he ht hν hd
    (by intro x; rw [hl,real_inner_smul_right])
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by obtain ⟨j,rfl⟩ := hn; omega)
  have step : π/ν = τ/n := by
    rw [div_eq_div_iff hν.ne' nz,mul_comm π,mul_comm τ,eq]
  rw [step]
  exact ⟨⟨n,hn,eq⟩,isotropic hc hf h0 hn he eq hl⟩

assert_kernel_only odd_force
assert_kernel_only minimal_step
assert_kernel_only projection
assert_kernel_only quantized
assert_kernel_only tangent_return
assert_kernel_only isotropic
assert_kernel_only smooth
assert_kernel_only reduce

end TetraStereo.Engine.RingSaddle.Passage.Period
end
