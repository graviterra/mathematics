import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPositionPeel
import TetraStereo.Engine.RingRotorRefFormDiff

/-!
# Removing the lower invisible coefficients before the scale limit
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

variable {m : ℕ} {D : ℝ → X → X}

/-- The two tests left after earlier invisible terms are discarded.
The first displacement input carries one extra power of scale. -/
def Tests (Q : X × X → X) (D : ℝ → X → X) : Prop :=
  ∀ (x : X) (u : X × X) (d : X),
    let z := fun s : ℝ => (s • x,(0:X))
    let J := fun s => fderiv ℝ Q (z s)
    let B := fun s => fderiv ℝ (fderiv ℝ Q) (z s)
    let C := fun s => fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) (z s)
    let v := ((0:X),d)
    let a := fun s : ℝ => ((0:X),D s x)
    let b := fun s : ℝ => ((0:X),fderiv ℝ (D s) x u.1)
    Tendsto (fun s : ℝ => jetOmega (J s) (B s) (s • a s) (b s) 0 u v) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun s : ℝ => s⁻¹ * jetDOmega (J s) (B s) (C s) (s • a s) (b s) 0 u v)
      (𝓝[≠] 0) (𝓝 0)

omit [FiniteDimensional ℝ X] in
theorem Remainder.rescale (h : Remainder Q F G m D)
    (aq : ContDiff ℝ ∞ Q) (af : Differentiable ℝ F) (ag : Differentiable ℝ G)
    (hd : ContDiff ℝ 1 (Function.uncurry D))
    {s : ℝ} (hs : s ≠ 0) (x : X) (z u v : X × X) :
    let J := fderiv ℝ Q z
    let B := fderiv ℝ (fderiv ℝ Q) z
    let C := fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) z
    let a := ((0:X),D s x)
    let b := ((0:X),fderiv ℝ (D s) x u.1)
    let r := ((0:X),F (s • x) - G (s • x))
    let w := ((0:X),fderiv ℝ F (s • x) u.1 - fderiv ℝ G (s • x) u.1)
    jetOmega J B r w 0 u v = s^m * jetOmega J B (s • a) b 0 u v ∧
    jetDOmega J B C r w 0 u v = s^m * jetDOmega J B C (s • a) b 0 u v := by
  intro J B C a b r w
  have hm := killed_forms aq (h s x) (h.derivative af ag hd hs x u.1) z u v
  change jetOmega J B (r - s^(m+1) • a) (w - s^m • b) 0 u v = 0 ∧
    jetDOmega J B C (r - s^(m+1) • a) (w - s^m • b) 0 u v = 0 at hm
  rw [← sub_self (0:X × X),jetOmega_sub,jetDOmega_sub] at hm
  rw [sub_eq_zero.mp hm.1,sub_eq_zero.mp hm.2,pow_succ,mul_smul]
  simp only [jetOmega,jetDOmega,jetN,jetT,map_smul,map_zero,add_zero,
    inner_add_right,real_inner_smul_right]
  constructor <;> ring

/-- Extract the two limiting equations using no information above order seven. -/
theorem Remainder.tests (h : Remainder (posMap hc t) F G m D)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hf : Work F U) (hG : Work G V) (hg₀ : G 0 = 0)
    (hj : SamePositions (posMap hc t) (posMap hg t))
    (hd : ContDiff ℝ 1 (Function.uncurry D)) (hm : m ≤ 4) :
    Tests (posMap hc t) D := by
  intro x u d z J B C v a b
  have e {s : ℝ} (hs : s ≠ 0) :=
    h.rescale (posMap_analytic hc af t).contDiff ((show ContDiff ℝ 1 F from af.contDiff).differentiable
      one_ne_zero) ((show ContDiff ℝ 1 G from ag.contDiff).differentiable one_ne_zero) hd hs x (z s) u v
  obtain ⟨h₁,h₂⟩ := form_comparison hc hg af ag hf hG hg₀ t hj x u d
  have idt : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  constructor
  · have p := (idt.pow (6-m)).mul h₁
    rw [mul_zero] at p
    refine p.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change s ≠ 0 at hs
    rw [(e hs).1]
    have k : s^(6-m)*s^m = s^6 := by
      rw [← pow_add,show 6-m+m = 6 by omega]
    rw [mul_left_comm (s^(6-m)),← mul_assoc (s^(6-m)),k]
    field_simp
    rfl
  · have p := (idt.pow (4-m)).mul h₂
    rw [mul_zero] at p
    refine p.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change s ≠ 0 at hs
    rw [(e hs).2]
    have k : s^(4-m)*s^m = s^4 := by
      rw [← pow_add,show 4-m+m = 4 by omega]
    rw [mul_left_comm (s^(4-m)),← mul_assoc (s^(4-m)),k]
    field_simp
    rfl

end Position

assert_kernel_only Position.Tests
assert_kernel_only Position.Remainder.rescale
assert_kernel_only Position.Remainder.tests

end TetraStereo.Engine.RingSaddle.Passage
end
