import TetraStereo.Combinatorics.UniversalStereo
import TetraStereo.Combinatorics.HexagonOrbitFrame

/-! # Polynomial mixed volumes from symbolic squared distances

Each ordered pair denotes the first point minus the second. A mixed
Gram determinant recovers the product of two signed volumes, including
when the frames have different origins. The diagonal case detects
coplanarity without choosing either orientation of the whole structure.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic
open HexagonStrip Universal
open scoped InnerProductSpace

variable {I α : Type} (D : I → I → Expr α)

def polarExpr (u v : I × I) : Expr α :=
  .rat (1/2) * (D u.1 v.2 + D u.2 v.1 - D u.1 v.1 - D u.2 v.2)

def mixedExpr (u v w x y z : I × I) : Expr α :=
  let g := polarExpr D
  g u x * (g v y * g w z - g v z * g w y) -
  g u y * (g v x * g w z - g v z * g w x) +
  g u z * (g v x * g w y - g v y * g w x)

def normalExpr (u v w : I × I) : Expr α :=
  let g := polarExpr D
  g u u * g v w - g u w * g v u

def planarTest (l a b r : I) (g : Geometry) : Formula α :=
  let u := (b,a)
  let v := (l,a)
  let w := (r,b)
  .and (.eq (mixedExpr D u v w u v w) 0) (g.sense.test (normalExpr D u v w))

private theorem normal_inner (u v w : V) :
    ⟪cp u v,cp u w⟫_ℝ = ⟪u,u⟫_ℝ * ⟪v,w⟫_ℝ - ⟪u,w⟫_ℝ * ⟪v,u⟫_ℝ := by
  simp only [PiLp.inner_apply]
  simp [cp,Fin.sum_univ_succ]
  ring

variable {D} {ρ : α → ℝ} {p : I → V}
  (h : ∀ i j, (D i j).eval ρ = ‖p i - p j‖^2)
include h

theorem eval_polar (u v : I × I) :
    (polarExpr D u v).eval ρ = ⟪p u.1-p u.2,p v.1-p v.2⟫_ℝ := by
  simp only [polarExpr,Expr.eval_mul,Expr.eval,h,
    norm_sub_sq_real,inner_sub_left,inner_sub_right]
  push_cast
  ring

theorem eval_mixed (u v w x y z : I × I) :
    (mixedExpr D u v w x y z).eval ρ =
      det (p u.1-p u.2) (p v.1-p v.2) (p w.1-p w.2) *
      det (p x.1-p x.2) (p y.1-p y.2) (p z.1-p z.2) := by
  simp only [mixedExpr,Expr.eval_mul,Expr.eval_add,Expr.eval_sub,eval_polar h,
    HexagonOrbit.mixed_gram]

theorem eval_normal (u v w : I × I) :
    (normalExpr D u v w).eval ρ =
      ⟪cp (p u.1-p u.2) (p v.1-p v.2),cp (p u.1-p u.2) (p w.1-p w.2)⟫_ℝ := by
  simp only [normalExpr,Expr.eval_mul,Expr.eval_sub,eval_polar h,normal_inner]

theorem planarTest_iff (l a b r : I) (g : Geometry) :
    (planarTest D l a b r g).Holds ρ ↔ (Constraint.alkene l a b r g).Holds p := by
  simp only [planarTest,Formula.Holds,Sense.test_iff,eval_mixed h,eval_normal h,
    Expr.eval_ofNat,Nat.cast_zero,mul_self_eq_zero,Constraint.Holds,alkene_iff]

assert_kernel_only eval_polar
assert_kernel_only eval_mixed
assert_kernel_only eval_normal
assert_kernel_only planarTest_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic
