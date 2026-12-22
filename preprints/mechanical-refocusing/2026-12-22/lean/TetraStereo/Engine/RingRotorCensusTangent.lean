import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusLinearize
import TetraStereo.Engine.RingRotorVolumeFlow
import TetraStereo.Engine.RingRotorEndpoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Newton variations preserve the canonical alternating form

The work identity supplies the symmetry of the derivative of the force.
With this symmetry, the alternating product of any two variations is
constant in time.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Filter Endpoint
open scoped InnerProductSpace Topology

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A V : ℝ → Y →L[ℝ] Y}

/-- The operator initial value problem along a fixed orbit. -/
structure Tangent (A V : ℝ → Y →L[ℝ] Y) : Prop where
  start : V 0 = ContinuousLinearMap.id ℝ Y
  variation : ∀ t, HasDerivAt V ((A t).comp (V t)) t

theorem Tangent.apply (h : Tangent A V) (u : Y) (t : ℝ) :
    HasDerivAt (fun s => V s u) (A t (V t u)) t := by
  simpa using (h.variation t).clm_apply (hasDerivAt_const t u)

theorem Tangent.derivative {H : Y → Y} {p : Y → ℝ → Y} {x : Y}
    (h : Tangent A V) (hc : Continuous (Function.uncurry p)) (h₀ : ∀ y, p y 0 = y)
    (hp : ∀ y t, HasDerivAt (p y) (H (p y t)) t)
    (ha : Continuous A) (hd : ∀ t, HasStrictFDerivAt H (A t) (p x t))
    (b : ℝ) : HasStrictFDerivAt (fun y => p y b) (V b) x :=
  flow_derivative hc h₀ hp ha hd (by simp [h.start]) h.apply b

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {U : X → ℝ} {F : X → X} {z : X × X}

/-- Conservative forces have symmetric differentials. -/
theorem symmetric (hu : Work F U) (hd : ContDiff ℝ 1 F) (x u v : X) :
    ⟪fderiv ℝ F x u,v⟫_ℝ = ⟪fderiv ℝ F x v,u⟫_ℝ := by
  let I : X →L[ℝ] X →L[ℝ] ℝ := innerSL ℝ
  have hh := I.hasFDerivAt.comp x ((hd.differentiable one_ne_zero x).hasFDerivAt.neg)
  have he := second_derivative_symmetric (f := U) (f' := I ∘ (-F)) hu hh u v
  change ⟪-fderiv ℝ F x u,v⟫_ℝ = ⟪-fderiv ℝ F x v,u⟫_ℝ at he
  simpa only [inner_neg_left,neg_inj] using he

theorem linear_field (hd : ContDiff ℝ 1 F) (z w : X × X) :
    fderiv ℝ (Flight.field F) z w = (w.2,fderiv ℝ F z.1 w.1) := by
  have h := hasFDerivAt_snd.prodMk
    ((hd.differentiable one_ne_zero z.1).hasFDerivAt.comp z hasFDerivAt_fst)
  exact DFunLike.congr_fun h.fderiv w

def coefficient (F : X → X) (p : ℝ → X × X) (t : ℝ) :=
  fderiv ℝ (Flight.field F) (p t)

variable {p : ℝ → X × X} {W : ℝ → (X × X) →L[ℝ] (X × X)}

theorem Tangent.velocity (h : Tangent (coefficient F p) W)
    (hd : ContDiff ℝ 1 F) (u : X × X) (t : ℝ) :
    HasDerivAt (fun s => (W s u).1) (W t u).2 t := by
  have he := (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (h.apply u t)
  rw [coefficient,linear_field hd] at he
  exact he

theorem Tangent.acceleration (h : Tangent (coefficient F p) W)
    (hd : ContDiff ℝ 1 F) (u : X × X) (t : ℝ) :
    HasDerivAt (fun s => (W s u).2) (fderiv ℝ F (p t).1 (W t u).1) t := by
  have he := (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (h.apply u t)
  rw [coefficient,linear_field hd] at he
  exact he

theorem Tangent.form (h : Tangent (coefficient F p) W)
    (hd : ContDiff ℝ 1 F) (hu : Work F U) (t : ℝ) (u v : X × X) :
    omega (W t u) (W t v) = omega u v := by
  have hw (s : ℝ) : HasDerivAt (fun r => omega (W r u) (W r v)) 0 s := by
    have e := ((h.velocity hd u s).inner ℝ (h.acceleration hd v s)).sub
      ((h.velocity hd v s).inner ℝ (h.acceleration hd u s))
    convert e using 1
    rw [← real_inner_comm (W s u).1,← real_inner_comm (W s v).1,
      symmetric hu hd _ (W s v).1 (W s u).1,real_inner_comm (W s u).2]
    exact (sub_self _).symm
  simpa only [h.start,ContinuousLinearMap.id_apply] using
    is_const_of_deriv_eq_zero (fun s => (hw s).differentiableAt) (fun s => (hw s).deriv) t 0

assert_kernel_only Tangent.apply
assert_kernel_only Tangent.derivative
assert_kernel_only symmetric
assert_kernel_only linear_field
assert_kernel_only Tangent.velocity
assert_kernel_only Tangent.acceleration
assert_kernel_only Tangent.form

end TetraStereo.Engine.RingSaddle.Passage.Census
end
