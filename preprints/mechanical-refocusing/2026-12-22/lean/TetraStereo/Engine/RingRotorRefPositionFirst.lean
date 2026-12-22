import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPositionScale

/-!
# The first limiting symplectic equation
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

namespace Position

variable {D : ℝ → X → X}

omit [FiniteDimensional ℝ X] in
private theorem limit_inner {J : ℝ → X × X →L[ℝ] X}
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

omit [FiniteDimensional ℝ X] in
theorem Tests.derivative (h : Tests Q D) (aq : ContDiff ℝ ∞ Q)
    (hd : ContDiff ℝ 1 (Function.uncurry D)) (x y : X) :
    fderiv ℝ Q 0 (0,fderiv ℝ (D 0) x y) = 0 := by
  let z := fun s : ℝ => (s • x,(0:X))
  have hz : Continuous z := by unfold z; fun_prop
  have da := (contDiff_infty_iff_fderiv.mp aq).2
  have db := (contDiff_infty_iff_fderiv.mp da).2
  let d := fderiv ℝ (D 0) x y
  have a : Continuous (fun s => ((0:X),D s x)) :=
    continuous_const.prodMk (hd.continuous.comp (continuous_id'.prodMk continuous_const))
  have b : Continuous (fun s => ((0:X),fderiv ℝ (D s) x y)) :=
    continuous_const.prodMk (scaled_continuous hd x y)
  have e := limit_inner (da.continuous.comp hz) (db.continuous.comp hz) a b
    (y,0) (0,d) (h x (y,0) d).1
  have e₀ : z 0 = 0 := by simp [z]
  rw [Function.comp_apply,e₀] at e
  exact inner_self_eq_zero.mp e

omit [FiniteDimensional ℝ X] in
/-- The scaled velocity response kills the whole leading coefficient.
First it kills its spatial derivative. The constant is fixed at the origin. -/
theorem Tests.first (h : Tests Q D) (aq : ContDiff ℝ ∞ Q)
    (hd : ContDiff ℝ 1 (Function.uncurry D))
    {m : ℕ} (he : Remainder Q F G m D) (hf : F 0 = G 0) (x : X) :
    fderiv ℝ Q 0 (0,D 0 x) = 0 := by
  let J := (fderiv ℝ Q 0).comp (ContinuousLinearMap.inr ℝ X X)
  have diff := scaled_differentiable hd 0
  have df (a : X) : fderiv ℝ (J ∘ D 0) a = 0 := by
    rw [(J.hasFDerivAt.comp a (diff a).hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun b => h.derivative aq hd a b
  have const := is_const_of_fderiv_eq_zero (J.differentiable.comp diff) df x 0
  change J (D 0 x) = 0
  refine const.trans ?_
  have ct : Continuous (fun s => J (D s 0)) :=
    J.continuous.comp (hd.continuous.comp (continuous_id'.prodMk continuous_const))
  refine tendsto_nhds_unique (ct.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto ?_
  refine (tendsto_const_nhds (x := (0:X))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h0 := he s 0 0
  rw [smul_zero,hf,sub_self,show ((0:X),(0:X)) = 0 by rfl,map_sub,map_zero,
    map_smul,zero_sub,neg_eq_zero] at h0
  exact ((smul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (show s ≠ 0 from hs))).symm

end Position

assert_kernel_only Position.Tests.derivative
assert_kernel_only Position.Tests.first

end TetraStereo.Engine.RingSaddle.Passage
end
