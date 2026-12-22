import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRoutePotential

/-!
# Two velocity inputs at the lower order suffice to locate each force discrepancy
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G : X → X} {U V : X → ℝ}
  {hc : Complete F} {hg : Complete G} {h : ℝ} {j m n : ℕ} {x : X}
  {t : ℝ} {Q R : X × X → X} {D : ℝ → X → X}

open scoped PositionCLM

def Two (m : ℕ) (Q R : X × X → X) : Prop :=
  Strip (m+1) Q R ∧
  AtRest (Y := X × X →L[ℝ] X × X →L[ℝ] X) m (fderiv ℝ (fderiv ℝ Q)) (fderiv ℝ (fderiv ℝ R))

theorem form_rest (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hw : Work F U) (t : ℝ) (x : X) (u : X × X) (d : X) :
    let Q := posMap hc t
    let J := fderiv ℝ Q (x, 0)
    let B := fderiv ℝ (fderiv ℝ Q) (x, 0)
    jetOmega J B (0, F x) (u.2, fderiv ℝ F x u.1) (d, 0) u (0, d) =
      Endpoint.omega u (0, d) := by
  simpa only [map_zero] using jetOmega_flow hc af hw t (x, 0) u (0, d)

theorem form_small (hc : Complete F) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hf : Work F U) (hG : Work G V) (hg₀ : G 0 = 0) (t : ℝ)
    (hj : Two m (posMap hc t) (posMap hg t)) (x : X) (u : X × X) (d : X) :
    let Q := posMap hc t
    let z := fun s : ℝ => (s • x, (0 : X))
    let J := fun s => fderiv ℝ Q (z s)
    let B := fun s => fderiv ℝ (fderiv ℝ Q) (z s)
    Tendsto (fun s : ℝ => (s ^ (m+1))⁻¹ * jetOmega (J s) (B s) (0, F (s • x) - G (s • x))
      (0, fderiv ℝ F (s • x) u.1 - fderiv ℝ G (s • x) u.1) 0 u (0, d))
      (𝓝[≠] 0) (𝓝 0) := by
  intro Q z J B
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
  have j := hj.1.ray f₁ g₁ x
  have b := hj.2.ray f₂ g₂ x
  have hz : ContinuousAt z 0 := by unfold z; fun_prop
  have jq := f₁.continuous.continuousAt.comp hz
  have jr := g₁.continuous.continuousAt.comp hz
  have bq := f₂.continuous.continuousAt.comp hz
  have br := g₂.continuous.continuousAt.comp hz
  have h := (jetOmega_transfer (n := m) jq jr bq br hξ hξ₀ hα hβ j b u (0,d)).neg
  rw [neg_zero] at h
  apply h.congr'
  refine Eventually.of_forall fun s => ?_
  have e := jetOmega_sub (J s) (B s) (0, F (s • x)) (u.2, fderiv ℝ F (s • x) u.1)
    (d, 0) (ξ s) (α s) (β s) u (0, d)
  rw [form_rest hc af hf t (s • x) u d,
    ← form_rest hg ag hG t (s • x) u d] at e
  dsimp only
  rw [← mul_neg, neg_sub]
  apply congrArg ((s ^ (m+1))⁻¹ * ·)
  simpa only [ξ, α, β, Prod.mk_sub_mk, sub_self] using e.symm

theorem form_limit (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hf : Work F U) (hG : Work G V) (hg₀ : G 0 = 0)
    (hj : Two m (posMap hc t) (posMap hg t))
    (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : Position.Remainder (posMap hc t) F G (m+1) D)
    (x y d : X) :
    let Q := posMap hc t
    let z := fun s : ℝ => (s • x,(0:X))
    let J := fun s => fderiv ℝ Q (z s)
    let B := fun s => fderiv ℝ (fderiv ℝ Q) (z s)
    Tendsto (fun s : ℝ => jetOmega (J s) (B s) (s • ((0:X),D s x))
      (0,fderiv ℝ (D s) x y) 0 (y,0) (0,d)) (𝓝[≠] 0) (𝓝 0) := by
  intro Q z J B
  have e {s : ℝ} (hs : s ≠ 0) :=
    he.rescale (posMap_analytic hc af t).contDiff ((show ContDiff ℝ 1 F from af.contDiff).differentiable
      one_ne_zero) ((show ContDiff ℝ 1 G from ag.contDiff).differentiable one_ne_zero)
      hd hs x (z s) (y,0) (0,d)
  refine (form_small hc hg af ag hf hG hg₀ t hj x (y,0) d).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  rw [(e hs).1]
  field_simp
  rfl

assert_kernel_only Two
assert_kernel_only form_rest
assert_kernel_only form_small
assert_kernel_only form_limit

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
