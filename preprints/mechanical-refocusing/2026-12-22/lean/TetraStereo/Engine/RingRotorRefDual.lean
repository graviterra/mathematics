import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefLine
import TetraStereo.Engine.RingRotorRefModeRange

/-!
# Testing a fixed launch site with a scalar endpoint observation
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}


omit [FiniteDimensional ℝ X] in
/-- The displacement block of a linear conservative flow is symmetric.
Testing against the reverse solution avoids a choice of eigenbasis. -/
theorem impulse_dual (ha : A.toLinearMap.IsSymmetric)
    (mq : Motion A q v) (hq : q 0 = 0) (mw : Motion A w u) (hw : w 0 = 0) (h : ℝ) :
    ⟪u 0,q h⟫_ℝ = ⟪w h,v 0⟫_ℝ := by
  let W := fun t => ⟪w (h-t),v t⟫_ℝ - ⟪-u (h-t),q t⟫_ℝ
  have dw (t : ℝ) : HasDerivAt W 0 t := by
    convert (((mw.reverse h).position t).inner ℝ (mq.velocity t)).sub
      (((mw.reverse h).velocity t).inner ℝ (mq.position t)) using 1
    have e : ⟪A (w (h-t)),q t⟫_ℝ = ⟪w (h-t), A (q t)⟫_ℝ := ha _ _
    rw [e]
    ring
  have eq := is_const_of_deriv_eq_zero (fun t => (dw t).differentiableAt)
    (fun t => (dw t).deriv) h 0
  simpa [W,hq,hw] using eq

omit [FiniteDimensional ℝ X] in
/-- A scalar reading which is constant across all launches annihilates
the entire linear displacement image at that lag. -/
theorem blind_linear (o : Offset F A b) (hc : Complete F) (hh : 0 ≤ h)
    (mq : Motion A q v) (hq : q 0 = 0)
    (hp : ∀ a : X, ⟪d,(hc.atTime h (x,a)).1⟫_ℝ = C) :
    ⟪d,q h⟫_ℝ = 0 := by
  obtain ⟨c,he⟩ := o.launch_bound hc mq hq x 0 h
  by_contra hn
  let s := (C + ‖d‖*c + 1) / ⟪d,q h⟫_ℝ
  have bound := (abs_real_inner_le_norm d _).trans
    (mul_le_mul_of_nonneg_left (he s h ⟨hh,le_rfl⟩) (norm_nonneg d))
  rw [inner_sub_right,real_inner_smul_right,arrive,hp,
    show s * ⟪d,q h⟫_ℝ = C + ‖d‖*c + 1 from div_mul_cancel₀ _ hn] at bound
  linarith [(neg_le_abs _).trans bound]

theorem blind_refocus (o : Offset F A b) (hc : Complete F) (hh : 0 ≤ h)
    (mw : Motion A w u) (hw : w 0 = 0)
    (hp : ∀ a : X, ⟪u 0,(hc.atTime h (x,a)).1⟫_ℝ = C) :
    w h = 0 := by
  obtain ⟨q,v,hq,hv,mq⟩ := linear_response A (w h)
  have hz := blind_linear o hc hh mq hq hp
  rw [impulse_dual o.paired mq hq mw hw,hv] at hz
  exact inner_self_eq_zero.mp hz

assert_kernel_only impulse_dual
assert_kernel_only blind_linear
assert_kernel_only blind_refocus

end TetraStereo.Engine.RingSaddle.Passage
end
