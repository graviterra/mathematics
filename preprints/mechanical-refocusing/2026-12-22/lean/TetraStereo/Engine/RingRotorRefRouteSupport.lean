import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteTwo

/-!
# The force discrepancy is supported on the refocusing subspace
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

omit [FiniteDimensional ℝ X] in
theorem zero_inner {J : ℝ → X × X →L[ℝ] X}
    {B : ℝ → X × X →L[ℝ] X × X →L[ℝ] X} {a b : ℝ → X × X}
    (hJ : Continuous J) (hB : Continuous B) (ha : Continuous a) (hb : Continuous b)
    (u v : X × X)
    (h : Tendsto (fun s : ℝ => jetOmega (J s) (B s) (s • a s) (b s) 0 u v)
      (𝓝[≠] 0) (𝓝 0)) :
    ⟪J 0 v,J 0 (b 0)⟫_ℝ = 0 := by
  have k : Continuous (fun s : ℝ => jetOmega (J s) (B s) (s • a s) (b s) 0 u v) := by
    unfold jetOmega jetN
    fun_prop
  have eq := tendsto_nhds_unique (k.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto h
  simpa only [jetOmega,jetN,zero_smul,map_zero,add_zero,zero_add,inner_zero_right,
    zero_sub,neg_eq_zero] using eq

theorem derivative_zero (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hf : Work F U) (hG : Work G V) (hg₀ : G 0 = 0)
    (hj : Two m (posMap hc t) (posMap hg t))
    (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : Position.Remainder (posMap hc t) F G (m+1) D) (x y : X) :
    fderiv ℝ (posMap hc t) 0 (0,fderiv ℝ (D 0) x y) = 0 := by
  have aq := (posMap_analytic hc af t).contDiff (n := ∞)
  let z := fun s : ℝ => (s • x,(0:X))
  have hz : Continuous z := by unfold z; fun_prop
  have da := (contDiff_infty_iff_fderiv.mp aq).2
  have db := (contDiff_infty_iff_fderiv.mp da).2
  let d := fderiv ℝ (D 0) x y
  have a : Continuous (fun s => ((0:X),D s x)) :=
    continuous_const.prodMk (hd.continuous.comp (continuous_id'.prodMk continuous_const))
  have b : Continuous (fun s => ((0:X),fderiv ℝ (D s) x y)) :=
    continuous_const.prodMk (Position.scaled_continuous hd x y)
  have e := zero_inner (da.continuous.comp hz) (db.continuous.comp hz) a b
    (y,0) (0,d) (form_limit af ag hf hG hg₀ hj hd he x y d)
  have e₀ : z 0 = 0 := by simp [z]
  rw [Function.comp_apply,e₀] at e
  exact inner_self_eq_zero.mp e

theorem support (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hf : Work F U) (hG : Work G V) (hg₀ : G 0 = 0)
    (hj : Two m (posMap hc t) (posMap hg t))
    (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ s x, F (s • x) - G (s • x) = s^(m+1+1) • D s x) (h₀ : D 0 0 = 0) (x : X) :
    fderiv ℝ (posMap hc t) (0,0) (0,D 0 x) = 0 := by
  have a : Position.Remainder (posMap hc t) F G (m+1) D := by
    intro s y z
    simp [he,Prod.smul_mk]
  let J := (fderiv ℝ (posMap hc t) 0).comp (ContinuousLinearMap.inr ℝ X X)
  have diff := Position.scaled_differentiable hd 0
  have df (a' : X) : fderiv ℝ (J ∘ D 0) a' = 0 := by
    rw [(J.hasFDerivAt.comp a' (diff a').hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun b => derivative_zero af ag hf hG hg₀ hj hd a a' b
  have const := is_const_of_fderiv_eq_zero (J.differentiable.comp diff) df x 0
  change J (D 0 x) = 0
  simpa only [Function.comp_apply,h₀,map_zero] using const

assert_kernel_only zero_inner
assert_kernel_only derivative_zero
assert_kernel_only support

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
