import TetraStereo.Combinatorics.UniversalMolSpatialPencil
import TetraStereo.Combinatorics.UniversalMolSpatialRatio
import TetraStereo.Combinatorics.UniversalMolDistancePlane
import TetraStereo.Combinatorics.UniversalCarbonArithmetic

/-! # Reflection programs in homogeneous coordinates

Three numerator polynomials share one positive denominator. An affine
translation and a reflection in a plane with a variable normal act by
fixed-size templates. A zero *constant* normal acts as the identity.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open Universal UniversalCarbon HexagonStrip Five
open scoped InnerProductSpace

abbrev Point := Fin 3 → ℚ

theorem xyz_sub (x y : Point) : xyz (x-y) = xyz x - xyz y := by
  ext i; simp [xyz]

theorem xyz_zero (a : Point) : xyz a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext i
    have e : (a i : ℝ) = 0 := congrArg (fun v : V => v i) h
    exact_mod_cast e
  rintro rfl
  ext i
  simp [xyz]

structure Hom (α : Type) where
  top : Vec α
  bot : Expr α

namespace Hom
variable {α : Type}

def Represents (ρ : α → ℝ) (h : Hom α) (x : V) :=
  0 < h.bot.eval ρ ∧ Vec.realize ρ h.top = h.bot.eval ρ • x

def lit (q : Point) : Vec α := fun i => .rat (q i)

def constant (q : Point) : Hom α := ⟨lit q,1⟩

def coord (v : Hom α) (k : Fin 3) : Ratio α := ⟨v.top k,v.bot⟩

def shift (a : Point) (p : Hom α) : Hom α :=
  ⟨plus p.top (scale p.bot (lit a)),p.bot⟩

def reflect (u : Vec α) (p : Hom α) : Hom α :=
  let r := innerExpr u u
  ⟨minus (scale r p.top) (scale (2 * innerExpr u p.top) u),r * p.bot⟩

def fixed (a : Point) (p : Hom α) := if a = 0 then p else reflect (lit a) p

def direction (a b : Point) (t : Expr α) : Vec α :=
  plus (scale (1-t*t) (lit a)) (scale t (lit b))

variable {ρ : α → ℝ} {h : Hom α} {x : V}

theorem lit_out (ρ : α → ℝ) (a : Point) : Vec.realize ρ (lit a) = xyz a := rfl

theorem direction_out (ρ : α → ℝ) (a b : Point) (t : Expr α) :
    Vec.realize ρ (direction a b t) = pencil (xyz a) (xyz b) (t.eval ρ) := by
  simp only [direction,realize_plus,realize_scale,lit_out,Expr.eval_mul,Expr.eval_sub,
    Expr.eval_ofNat,pencil,pow_two,Nat.cast_one]

theorem constant_out (ρ : α → ℝ) (a : Point) :
    Represents ρ (constant a) (xyz a) := by simp [Represents,constant,lit_out]

theorem Represents.coord (s : Represents ρ h x) (k : Fin 3) :
    Ratio.Gives ρ (h.coord k) (x k) := by
  refine ⟨s.1,?_⟩
  have e : (h.top k).eval ρ = h.bot.eval ρ * x k :=
    congrArg (fun v : V => v k) s.2
  exact e.trans (mul_comm _ _)

theorem Represents.shift (s : Represents ρ h x) (a : Point) :
    Represents ρ (shift a h) (x + xyz a) := by
  refine ⟨s.1,?_⟩
  simp only [Hom.shift,realize_plus,realize_scale,lit_out,s.2,smul_add]

theorem Represents.reflect (s : Represents ρ h x) (u : Vec α)
    (ne : Vec.realize ρ u ≠ 0) :
    Represents ρ (reflect u h) (refl (Vec.realize ρ u) x) := by
  have pos := real_inner_self_pos.mpr ne
  refine ⟨?_,?_⟩
  · simp only [Hom.reflect,Expr.eval_mul,eval_innerExpr]
    exact mul_pos pos s.1
  simp only [Hom.reflect,realize_minus,realize_scale,Expr.eval_mul,Expr.eval_ofNat,
    eval_innerExpr,s.2,real_inner_smul_right,refl,smul_sub,smul_smul]
  congr 2
  push_cast
  field_simp

theorem Represents.fixed (s : Represents ρ h x) (a : Point) :
    Represents ρ (fixed a h) (refl (xyz a) x) := by
  rw [Hom.fixed]
  split
  · next eq => simpa [refl,(xyz_zero a).mpr eq] using s
  next ne => exact s.reflect (lit a) (mt (xyz_zero a).mp ne)

assert_kernel_only Represents.reflect
assert_kernel_only Represents.fixed
assert_kernel_only Represents.coord
assert_kernel_only direction_out
end Hom
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
