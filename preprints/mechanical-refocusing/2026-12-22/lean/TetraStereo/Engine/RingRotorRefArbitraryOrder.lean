import TetraStereo.Engine.RingRotorRefPositionCoefficient

/-!
# Three velocity inputs at arbitrary total order

For an unresolved term of degree m+1 we use the two transfer
lemmas and the first and third order tests from the order-seven argument.
-/
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology ContDiff
open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {h t : ℝ} {hc : Complete F} {hg : Complete G}
  {x y p d : X} {z : X × X} {n : ℕ}
  {A T P H K S : X →L[ℝ] X} {M N : ℝ → X → X}
  {Q R : X × X → X}

open scoped PositionCLM
variable {m : ℕ} {D : ℝ → X → X}

/-- The strips sufficient for testing a term of degree m+1. -/
def PositionStrips (m : ℕ) (Q R : X × X → X) : Prop :=
  AtRest (m+2) (fderiv ℝ Q) (fderiv ℝ R) ∧
  AtRest (Y := X × X →L[ℝ] X × X →L[ℝ] X) (m+1) (fderiv ℝ (fderiv ℝ Q)) (fderiv ℝ (fderiv ℝ R)) ∧
  AtRest (Y := X × X →L[ℝ] X × X →L[ℝ] X × X →L[ℝ] X) m (fderiv ℝ (fderiv ℝ (fderiv ℝ Q)))
    (fderiv ℝ (fderiv ℝ (fderiv ℝ R)))

namespace PositionStrips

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
variation give little-o of orders m+2 and m+1 in the two form tests. -/
theorem compare_forms (hc : Complete F) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hf : Work F U) (hG : Work G V) (hg₀ : G 0 = 0) (t : ℝ)
    (hj : PositionStrips m (posMap hc t) (posMap hg t)) (x : X) (u : X × X) (d : X) :
    let Q := posMap hc t
    let z := fun s : ℝ => (s • x, (0 : X))
    let J := fun s => fderiv ℝ Q (z s)
    let B := fun s => fderiv ℝ (fderiv ℝ Q) (z s)
    let C := fun s => fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) (z s)
    Tendsto (fun s : ℝ => (s ^ (m+2))⁻¹ * jetOmega (J s) (B s) (0, F (s • x) - G (s • x))
      (0, fderiv ℝ F (s • x) u.1 - fderiv ℝ G (s • x) u.1) 0 u (0, d))
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun s : ℝ => (s ^ (m+1))⁻¹ * jetDOmega (J s) (B s) (C s) (0, F (s • x) - G (s • x))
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
  have f₁ := (contDiff_infty_iff_fderiv.mp hq).2
  have g₁ := (contDiff_infty_iff_fderiv.mp hr).2
  have f₂ := (contDiff_infty_iff_fderiv.mp f₁).2
  have g₂ := (contDiff_infty_iff_fderiv.mp g₁).2
  have f₃ := (contDiff_infty_iff_fderiv.mp f₂).2
  have g₃ := (contDiff_infty_iff_fderiv.mp g₂).2
  have j := hj.1.ray f₁ g₁ x
  have b := hj.2.1.ray f₂ g₂ x
  have c := hj.2.2.ray f₃ g₃ x
  have hz : ContinuousAt z 0 := by unfold z; fun_prop
  have jq := f₁.continuous.continuousAt.comp hz
  have jr := g₁.continuous.continuousAt.comp hz
  have bq := f₂.continuous.continuousAt.comp hz
  have br := g₂.continuous.continuousAt.comp hz
  constructor
  · have h := (jetOmega_transfer (n := m+1) jq jr bq br hξ hξ₀ hα hβ j b u (0,d)).neg
    rw [neg_zero] at h
    apply h.congr'
    refine Eventually.of_forall fun s => ?_
    have e := jetOmega_sub (J s) (B s) (0, F (s • x)) (u.2, fderiv ℝ F (s • x) u.1)
      (d, 0) (ξ s) (α s) (β s) u (0, d)
    rw [(forms_at_rest hc af hf t (s • x) u d).1,
      ← (forms_at_rest hg ag hG t (s • x) u d).1] at e
    dsimp only
    rw [← mul_neg, neg_sub]
    apply congrArg ((s ^ (m+2))⁻¹ * ·)
    simpa only [ξ, α, β, Prod.mk_sub_mk, sub_self] using e.symm
  · have h := (jetDOmega_transfer (n := m) jq jr bq br
      (f₃.continuous.continuousAt.comp hz) (g₃.continuous.continuousAt.comp hz)
      hξ hξ₀ hα hβ j b c u (0,d)).neg
    rw [neg_zero] at h
    apply h.congr'
    refine Eventually.of_forall fun s => ?_
    have e := jetDOmega_sub (J s) (B s) (C s) (0, F (s • x)) (u.2, fderiv ℝ F (s • x) u.1)
      (d, 0) (ξ s) (α s) (β s) u (0, d)
    rw [(forms_at_rest hc af hf t (s • x) u d).2] at e
    dsimp only [Function.comp_apply, z]
    rw [← mul_neg, neg_sub, (forms_at_rest hg ag hG t (s • x) u d).2]
    apply congrArg ((s ^ (m+1))⁻¹ * ·)
    simpa only [ξ, α, β, Prod.mk_sub_mk, sub_self] using e.symm

theorem tests (h : Position.Remainder (posMap hc t) F G m D)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hf : Work F U) (hG : Work G V) (hg₀ : G 0 = 0)
    (hj : PositionStrips m (posMap hc t) (posMap hg t))
    (hd : ContDiff ℝ 1 (Function.uncurry D)) :
    Position.Tests (posMap hc t) D := by
  intro x u d z J B C v a b
  have e {s : ℝ} (hs : s ≠ 0) :=
    h.rescale (posMap_analytic hc af t).contDiff ((show ContDiff ℝ 1 F from af.contDiff).differentiable
      one_ne_zero) ((show ContDiff ℝ 1 G from ag.contDiff).differentiable one_ne_zero) hd hs x (z s) u v
  obtain ⟨h₁,h₂⟩ := compare_forms hc hg af ag hf hG hg₀ t hj x u d

  constructor
  · have p := (show Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).pow 2
    have q := p.mul h₁
    rw [mul_zero] at q
    refine q.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change s ≠ 0 at hs
    rw [(e hs).1, pow_add]
    field_simp
    rfl
  · refine h₂.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change s ≠ 0 at hs
    rw [(e hs).2, pow_succ]
    field_simp
    rfl

end PositionStrips

/-- A coefficient of force of degree m+1 is invisible everywhere
if the two position tests cannot distinguish it at the origin. -/
theorem Cubic.coefficient_of_strips (c : Cubic F P A T N)
    (r : Split F U A T) (af : AnalyticOnNhd ℝ F univ)
    (hg : Complete G) (ag : AnalyticOnNhd ℝ G univ) (hG : Work G V)
    (hg₀ : G 0 = 0) (ho : ∀ x, F (-x) = -F x)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, PositionStrips m (posMap r.complete |t|) (posMap hg |t|))
    (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ s x, F (s • x) - G (s • x) - s^(m+1) • D s x ∈ quiet A T L)
    (x : X) : D 0 x ∈ quiet A T L := by
  apply c.quiet_derivatives r af
  intro t ht Q
  have e : Position.Remainder Q F G m D := by
    intro s y z
    have q := r.quiet_vertical hl hn (he s y) ht z
    rw [← velocity_observe r.complete r.regular] at q
    simpa only [Q,posMap,velocityDerivative,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply,Prod.smul_mk,Prod.mk_sub_mk,smul_zero,sub_zero] using q
  have a : ContDiff ℝ ∞ Q := (posMap_analytic r.complete af _).contDiff
  have eq := PositionStrips.tests e af ag r.work hG hg₀ (hj t ht) hd
  have first := eq.first a hd e (c.still.trans hg₀.symm) x
  exact ⟨first,eq.third a hd (position_second_zero r.complete af ho |t|)
    (position_surjective r.complete af |t|) x first⟩

assert_kernel_only Cubic.coefficient_of_strips

end TetraStereo.Engine.RingSaddle.Passage
end
