import TetraStereo.Engine.RingRotorRefFormFlow
import TetraStereo.Engine.RingRotorRefOmega

/-!
# Testing the difference of two Newton fields against one position jet

At each launch, the two true pullbacks agree. Evaluate both position jets
on the second field first. Their comparison error is the negative of the
first position jet evaluated on the field difference. Only the second
field needs to vanish at the origin.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology ContDiff PositionCLM

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ}

private theorem forms_at_rest (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hw : Work F U) (t : ℝ) (x : X) (u : X × X) (d : X) :
    let Q := posMap hc t
    let J := fderiv ℝ Q (x, 0)
    let B := fderiv ℝ (fderiv ℝ Q) (x, 0)
    let C := fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) (x, 0)
    jetOmega J B (0, F x) (u.2, fderiv ℝ F x u.1) (d, 0) u (0, d) =
      Endpoint.omega u (0, d) ∧
    jetDOmega J B C (0, F x) (u.2, fderiv ℝ F x u.1) (d, 0) u (0, d) = 0 := by
  refine ⟨?_, jetDOmega_flow hc af hw t (x, 0) u d⟩
  simpa only [map_zero] using jetOmega_flow hc af hw t (x, 0) u (0, d)

/-- Along a ray of resting launches the force discrepancy and its first
variation give little-o of orders six and five in the two form tests. -/
theorem form_comparison (hc : Complete F) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hf : Work F U) (hG : Work G V) (hg₀ : G 0 = 0) (t : ℝ)
    (hj : SamePositions (posMap hc t) (posMap hg t)) (x : X) (u : X × X) (d : X) :
    let Q := posMap hc t
    let z := fun s : ℝ => (s • x, (0 : X))
    let J := fun s => fderiv ℝ Q (z s)
    let B := fun s => fderiv ℝ (fderiv ℝ Q) (z s)
    let C := fun s => fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) (z s)
    Tendsto (fun s : ℝ => (s ^ 6)⁻¹ * jetOmega (J s) (B s) (0, F (s • x) - G (s • x))
      (0, fderiv ℝ F (s • x) u.1 - fderiv ℝ G (s • x) u.1) 0 u (0, d))
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun s : ℝ => (s ^ 5)⁻¹ * jetDOmega (J s) (B s) (C s) (0, F (s • x) - G (s • x))
      (0, fderiv ℝ F (s • x) u.1 - fderiv ℝ G (s • x) u.1) 0 u (0, d))
      (𝓝[≠] 0) (𝓝 0) := by
  intro Q z J B C
  let ξ := fun s : ℝ => ((0 : X), G (s • x))
  let α := fun s : ℝ => (u.2, fderiv ℝ G (s • x) u.1)
  let β := fun _ : ℝ => (d, (0 : X))
  have hd : ContDiff ℝ 1 G := ag.contDiff
  have hξ : DifferentiableAt ℝ ξ 0 := by
    have dg := hd.differentiable one_ne_zero
    unfold ξ
    fun_prop
  have hξ₀ : ξ 0 = 0 := by simp [ξ, hg₀]
  have hα : ContinuousAt α 0 := by
    have ha := hd.continuous_fderiv one_ne_zero
    unfold α
    fun_prop
  have hβ : ContinuousAt β 0 := continuousAt_const
  have hq : ContDiff ℝ ∞ (posMap hc t) := (posMap_analytic hc af t).contDiff
  have hr : ContDiff ℝ ∞ (posMap hg t) := (posMap_analytic hg ag t).contDiff
  constructor
  · have h := (hj.jetOmega hq hr hξ hξ₀ hα hβ x u (0, d)).neg
    rw [neg_zero] at h
    apply h.congr'
    refine Eventually.of_forall fun s => ?_
    have e := jetOmega_sub (J s) (B s) (0, F (s • x)) (u.2, fderiv ℝ F (s • x) u.1)
      (d, 0) (ξ s) (α s) (β s) u (0, d)
    rw [(forms_at_rest hc af hf t (s • x) u d).1,
      ← (forms_at_rest hg ag hG t (s • x) u d).1] at e
    dsimp only
    rw [← mul_neg, neg_sub]
    apply congrArg ((s ^ 6)⁻¹ * ·)
    simpa only [ξ, α, β, Prod.mk_sub_mk, sub_self] using e.symm
  · have h := (hj.jetDOmega hq hr hξ hξ₀ hα hβ x u (0, d)).neg
    rw [neg_zero] at h
    apply h.congr'
    refine Eventually.of_forall fun s => ?_
    have e := jetDOmega_sub (J s) (B s) (C s) (0, F (s • x)) (u.2, fderiv ℝ F (s • x) u.1)
      (d, 0) (ξ s) (α s) (β s) u (0, d)
    rw [(forms_at_rest hc af hf t (s • x) u d).2] at e
    dsimp only
    rw [← mul_neg, neg_sub, (forms_at_rest hg ag hG t (s • x) u d).2]
    apply congrArg ((s ^ 5)⁻¹ * ·)
    simpa only [ξ, α, β, Prod.mk_sub_mk, sub_self] using e.symm

assert_kernel_only form_comparison

end TetraStereo.Engine.RingSaddle.Passage
end
