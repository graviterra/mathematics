import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeSlope

/-!
# The power law for the integrated energy deficit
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

theorem measure_relation (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (E : ℝ) (hE : 0 < E) :
    volume.real (shell V E) = ((Module.finrank ℝ X:ℝ)+1)*J V E/E := by
  have b : Bound V τ := fun x => coercive hc hf hw v0 he ht x
  have k := b.J_eq ht hw.diff.continuous E
  rw [← mean_kinetic hc hf hw v0 he ht hE,b.momentum ht hw.diff.continuous] at k
  apply (eq_div_iff hE.ne').mpr
  linarith

theorem J_deriv (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (E : ℝ) (hE : 0 < E) : HasDerivAt (J V) (volume.real (shell V E)) E := by
  have b : Bound V τ := fun x => coercive hc hf hw v0 he ht x
  rw [measure_relation hc hf hw v0 he ht E hE]
  exact supported_derivative (fun x y h => by
    rw [← measure_relation hc hf hw v0 he ht x h]
    exact b.support ht hw.diff.continuous x y) hE

theorem J_scale (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    {E s : ℝ} (hE : 0 < E) (hs : 0 < s) :
    J V (s^2*E) = (s^2)^(Module.finrank ℝ X+1) * J V E := by
  let n := Module.finrank ℝ X
  let u := fun x : ℝ => J V x / x^(n+1)
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt u 0 x := by
    have k := (J_deriv hc hf hw v0 he ht x hx).div
      ((hasDerivAt_id' x).pow (n+1)) (show x^(n+1) ≠ 0 from by positivity)
    rw [measure_relation hc hf hw v0 he ht x hx] at k
    convert k using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    change 0 = (((n:ℝ)+1)*J V x/x*x^(n+1) - J V x*(((n:ℝ)+1)*x^n)) / _
    rw [pow_succ]
    field_simp
    ring
  have eq : u (s^2*E) = u E := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (d x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (d x hx).deriv) (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr hE)
  unfold u at eq
  rw [mul_pow,div_eq_div_iff (by positivity) (by positivity)] at eq
  exact mul_right_cancel₀ (show E^(n+1) ≠ 0 from by positivity) (eq.trans (by ring))

assert_kernel_only measure_relation
assert_kernel_only J_deriv
assert_kernel_only J_scale



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
