import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusConjugate
import TetraStereo.Engine.RingRotorVolumeVariation

/-!
# The exact phase map is symplectic

A continuous linear initial value problem supplies the derivative of
the exact Newton flow. No a priori differentiable dependence of solutions
on initial data is required.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Filter Endpoint
open scoped Topology

theorem operator_variation {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {A : ℝ → Y →L[ℝ] Y} (ha : Continuous A) :
    ∃ V, Tangent A V := by
  have hb := (ContinuousLinearMap.compL ℝ Y Y Y).continuous.comp ha
  obtain ⟨V,hi,hv⟩ := variation hb (ContinuousLinearMap.id ℝ Y)
  exact ⟨V,hi,hv⟩

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {U : X → ℝ} {F : X → X}

/-- All first variations, as a function of time for one fixed launch. -/
def jacobian (hc : Complete F) (z : X × X) (t : ℝ) :=
  fderiv ℝ (hc.atTime t) z

theorem linearization (hc : Complete F) (hd : ContDiff ℝ 1 F) (z : X × X) :
    Tangent (coefficient F (hc.flow z)) (jacobian hc z) ∧
      ∀ t, HasStrictFDerivAt (hc.atTime t) (jacobian hc z t) z := by
  have hf : ContDiff ℝ 1 (Flight.field F) := by unfold Flight.field; fun_prop
  have hp : Continuous (hc.flow z) :=
    continuous_iff_continuousAt.mpr fun t => (hc.solves z t).continuousAt
  have ha : Continuous (coefficient F (hc.flow z)) :=
    (hf.continuous_fderiv one_ne_zero).comp hp
  obtain ⟨V,hv⟩ := operator_variation ha
  have hh : Continuous (Function.uncurry hc.flow) := (hc.continuous hd).comp continuous_swap
  have he (t : ℝ) : HasStrictFDerivAt (hc.atTime t) (V t) z :=
    hv.derivative (x := z) hh hc.start hc.solves ha (fun _ =>
      hf.hasStrictFDerivAt one_ne_zero) t
  rw [show jacobian hc z = V from funext fun t => (he t).hasFDerivAt.fderiv]
  exact ⟨hv,he⟩

theorem symplectic (hc : Complete F) (hd : ContDiff ℝ 1 F) (hu : Work F U) (t : ℝ) :
    Symplectic (hc.atTime t) :=
  ⟨fun z => ((linearization hc hd z).2 t).hasFDerivAt.differentiableAt,
    fun z => (linearization hc hd z).1.form hd hu t⟩

omit [FiniteDimensional ℝ X] in
theorem reversible (hc : Complete F) (hd : ContDiff ℝ 1 F) (t : ℝ) :
    Endpoint.Reversible (hc.atTime t) := by
  intro z
  have hh := hc.actual hd ((hc.run z).reverse t) t
  simpa only [sub_zero,sub_self,hc.start,Complete.atTime,rev] using hh

omit [FiniteDimensional ℝ X] in
theorem conserves (hc : Complete F) (hu : Work F U) (t : ℝ) :
    Endpoint.Conserves (hc.atTime t) U := by
  intro z
  simpa only [Complete.atTime,hc.start,kinetic] using (hc.run z).energy hu 0 t

omit [FiniteDimensional ℝ X] in
theorem generated (hc : Complete F) (hd : ContDiff ℝ 1 F) (t : ℝ) :
    GeneratedBy (hc.atTime t) F := by
  refine ⟨hc.atTime,hc.start,?_,?_⟩
  · intro z
    simpa only [hc.start] using hc.solves z 0
  · intro s z
    rw [← hc.at_add hd,← hc.at_add hd,add_comm]

theorem conjugate_times (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (z : X × X) :
    IsClosed (conjugate (jacobian hc z)) ∧ IsDiscrete (conjugate (jacobian hc z)) :=
  closed_discrete (linearization hc hd z).1 hd hu

assert_kernel_only operator_variation
assert_kernel_only linearization
assert_kernel_only symplectic
assert_kernel_only reversible
assert_kernel_only conserves
assert_kernel_only generated
assert_kernel_only conjugate_times

end TetraStereo.Engine.RingSaddle.Passage.Census
end
