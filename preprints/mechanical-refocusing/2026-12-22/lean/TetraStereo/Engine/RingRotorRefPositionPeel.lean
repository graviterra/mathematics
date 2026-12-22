import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPositionData
import TetraStereo.Engine.RingRotorRefForm

/-!
# Differentiating the discarded part of a force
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

/-- A direction whose translations are undetectable at every launch. -/
def Killed (Q : X × X → X) (v : X × X) : Prop :=
  ∀ z, fderiv ℝ Q z v = 0

omit [FiniteDimensional ℝ X] in
private theorem d_killed {v : X × X} (h : Killed Q v) (aq : ContDiff ℝ ∞ Q)
    (z u : X × X) : fderiv ℝ (fderiv ℝ Q) z u v = 0 := by
  have dj := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp aq).2).1
  have a := (dj z).hasFDerivAt.clm_apply (hasFDerivAt_const v z (𝕜 := ℝ))
  rw [show (fun y => fderiv ℝ Q y v) = fun _ => 0 from funext h] at a
  simpa using DFunLike.congr_fun (a.unique (hasFDerivAt_const 0 z (𝕜 := ℝ))) u

omit [FiniteDimensional ℝ X] in
private theorem dd_killed {v : X × X} (h : Killed Q v) (aq : ContDiff ℝ ∞ Q)
    (z u w : X × X) : fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) z u w v = 0 := by
  have b := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp aq).2).2
  have db := (contDiff_infty_iff_fderiv.mp b).1
  have a := ((db z).hasFDerivAt.clm_apply (hasFDerivAt_const w z (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const v z (𝕜 := ℝ))
  have e : (fun y => fderiv ℝ (fderiv ℝ Q) y w v) = fun _ => 0 := funext fun y => d_killed h aq y w
  rw [e] at a
  simpa using DFunLike.congr_fun (a.unique (hasFDerivAt_const 0 z (𝕜 := ℝ))) u

omit [FiniteDimensional ℝ X] in
theorem killed_forms {v w : X × X} (aq : ContDiff ℝ ∞ Q) (hv : Killed Q v)
    (hw : Killed Q w) (z u p : X × X) :
    let J := fderiv ℝ Q z
    let B := fderiv ℝ (fderiv ℝ Q) z
    let C := fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) z
    jetOmega J B v w 0 u p = 0 ∧ jetDOmega J B C v w 0 u p = 0 := by
  simp only [jetOmega,jetDOmega,jetN,jetT,d_killed hv aq,d_killed hw aq,hw z,
    dd_killed hv aq,map_zero,add_zero,inner_zero_right,sub_self,and_self]

variable {D : ℝ → X → X} {m : ℕ}

/-- At degree m+1, remove a force difference and differentiate in
the rescaled position. We need no smoothness of a basis of the kernel. -/
def Remainder (Q : X × X → X) (F G : X → X) (m : ℕ) (D : ℝ → X → X) : Prop :=
  ∀ (s : ℝ) (x : X), Killed Q ((0,F (s • x) - G (s • x)) - s^(m+1) • ((0:X),D s x))


omit [FiniteDimensional ℝ X] in
theorem scaled_derivative (hd : ContDiff ℝ 1 (Function.uncurry D)) (s : ℝ) (x y : X) :
    fderiv ℝ (D s) x y = fderiv ℝ (Function.uncurry D) (s,x) (0,y) := by
  have h := (hd.differentiable one_ne_zero (s,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id x))
  exact DFunLike.congr_fun h.fderiv y

omit [FiniteDimensional ℝ X] in
theorem scaled_differentiable (hd : ContDiff ℝ 1 (Function.uncurry D)) (s : ℝ) :
    Differentiable ℝ (D s) :=
  (hd.differentiable one_ne_zero).comp (g := Function.uncurry D) (f := fun x => (s,x)) (by fun_prop)

omit [FiniteDimensional ℝ X] in
theorem scaled_continuous (hd : ContDiff ℝ 1 (Function.uncurry D)) (x y : X) :
    Continuous (fun s => fderiv ℝ (D s) x y) := by
  simp only [scaled_derivative hd]
  exact ((hd.continuous_fderiv one_ne_zero).comp (continuous_id'.prodMk continuous_const)).clm_apply
    continuous_const

omit [FiniteDimensional ℝ X] in
theorem Remainder.derivative (h : Remainder Q F G m D)
    (af : Differentiable ℝ F) (ag : Differentiable ℝ G)
    (hd : ContDiff ℝ 1 (Function.uncurry D))
    {s : ℝ} (hs : s ≠ 0) (x y : X) :
    Killed Q ((0,fderiv ℝ F (s • x) y - fderiv ℝ G (s • x) y) -
      s^m • ((0:X),fderiv ℝ (D s) x y)) := by
  intro z
  let J := (fderiv ℝ Q z).comp (ContinuousLinearMap.inr ℝ X X)
  have e : (fun a => J (F (s • a) - G (s • a) - s^(m+1) • D s a)) = fun _ => 0 := by
    funext a
    have hm := h s a z
    simpa only [J,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,Prod.smul_mk,
      smul_zero,Prod.mk_sub_mk,sub_zero] using hm
  have ds := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul s
  have a := (af (s • x)).hasFDerivAt.comp x ds
  have b := (ag (s • x)).hasFDerivAt.comp x ds
  have g := J.hasFDerivAt.comp x ((a.sub b).sub
    ((scaled_differentiable hd s x).hasFDerivAt.const_smul (s^(m+1))))
  simp only [Function.comp_def,Pi.sub_apply,Pi.smul_apply] at g
  rw [e] at g
  have hg := DFunLike.congr_fun (g.unique (hasFDerivAt_const (0:X) x)) y
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,map_smul,map_sub,
    ContinuousLinearMap.zero_apply,pow_succ',mul_smul,← smul_sub] at hg
  have he := (smul_eq_zero.mp hg).resolve_left hs
  rw [map_sub,map_smul]
  change J (_ - _) - s^m • J _ = 0
  rw [map_sub]
  exact he

end Position

assert_kernel_only Position.Killed
assert_kernel_only Position.killed_forms
assert_kernel_only Position.Remainder
assert_kernel_only Position.scaled_derivative
assert_kernel_only Position.scaled_differentiable
assert_kernel_only Position.scaled_continuous
assert_kernel_only Position.Remainder.derivative

end TetraStereo.Engine.RingSaddle.Passage
end
