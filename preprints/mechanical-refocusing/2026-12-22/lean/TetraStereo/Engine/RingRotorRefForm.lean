import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorEndpoint
import Mathlib.Tactic.Abel

/-!
# The canonical form from the first three position derivatives

Keep the generator and its two variations as independent inputs.
The form and its vertical derivative are linear in these three inputs
together, even at a singular position projection.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (J : X × X →L[ℝ] X)
  (B : X × X →L[ℝ] X × X →L[ℝ] X)
  (C : X × X →L[ℝ] X × X →L[ℝ] X × X →L[ℝ] X)
  (Xf Xu Xv Yf Yu Yv u v : X × X)

/-- Variation of the final velocity, written using position derivatives. -/
def jetN := B u Xf + J Xu

/-- For a vertical increment v the Newton field has zero mixed derivative.
These are the three surviving terms in the derivative of the velocity variation. -/
def jetT := C v u Xf + B u Xv + B v Xu

/-- Pullback of the canonical form in position coordinates. -/
def jetOmega : ℝ :=
  ⟪J u, jetN J B Xf Xv v⟫_ℝ - ⟪J v, jetN J B Xf Xu u⟫_ℝ

/-- Derivative of the pulled back form along the vertical increment v. -/
def jetDOmega : ℝ :=
  ⟪B v u, jetN J B Xf Xv v⟫_ℝ + ⟪J u, jetT B C Xf Xv Xv v v⟫_ℝ -
  ⟪B v v, jetN J B Xf Xu u⟫_ℝ - ⟪J v, jetT B C Xf Xu Xv u v⟫_ℝ

theorem jetOmega_sub :
    jetOmega J B (Xf - Yf) (Xu - Yu) (Xv - Yv) u v =
      jetOmega J B Xf Xu Xv u v - jetOmega J B Yf Yu Yv u v := by
  simp only [jetOmega, jetN, map_sub, inner_add_right, inner_sub_right]
  abel

theorem jetDOmega_sub :
    jetDOmega J B C (Xf - Yf) (Xu - Yu) (Xv - Yv) u v =
      jetDOmega J B C Xf Xu Xv u v - jetDOmega J B C Yf Yu Yv u v := by
  simp only [jetDOmega, jetN, jetT, map_sub, inner_add_right, inner_sub_right]
  abel

assert_kernel_only jetN
assert_kernel_only jetT
assert_kernel_only jetOmega
assert_kernel_only jetDOmega
assert_kernel_only jetOmega_sub
assert_kernel_only jetDOmega_sub

end TetraStereo.Engine.RingSaddle.Passage
end
