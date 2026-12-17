import TetraStereo.Combinatorics.UniversalMolJointRecode
import TetraStereo.Combinatorics.UniversalMolJointInverse

/-!
# A polynomial pivot switch shared by every rank of a root code

For a nonnegative test d, the polynomial d times its simultaneous
reciprocal is zero at the zeroes and one everywhere else on the real
root set. This turns a list of conditional pivot choices into a
single word of rational polynomials.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal Universal.Cell HexagonStrip HexagonCage

open Axis
variable {I : Type}

def blend (g : Scalar) (a b : Word I Scalar) : Word I Scalar :=
  assemble fun s => g * entry a s + (1-g) * entry b s

theorem blend_one {t : ℝ} {g : Scalar} (one : g.eval (fun _ => t) = 1)
    (a b : Word I Scalar) : (blend g a b).eval t = a.eval t := by
  simp only [blend,assemble,Word.eval,entry,Expr.eval_add,Expr.eval_mul,Expr.eval_sub,
    Expr.eval_ofNat,Nat.cast_one,one,one_mul,sub_self,zero_mul,add_zero]
  rfl

theorem blend_zero {t : ℝ} {g : Scalar} (zero : g.eval (fun _ => t) = 0)
    (a b : Word I Scalar) : (blend g a b).eval t = b.eval t := by
  simp only [blend,assemble,Word.eval,entry,Expr.eval_add,Expr.eval_mul,Expr.eval_sub,
    Expr.eval_ofNat,Nat.cast_one,zero,zero_mul,sub_zero,one_mul,zero_add]
  rfl

def stitch (c : RootCode) (d : I → Scalar) (w : Option I → Word I Scalar) :
    List I → Word I Scalar
  | [] => w none
  | i::is =>
    let g := d i * inverse c (d i)
    blend g (w (some i)) (stitch c d w is)

theorem stitch_spec {c : RootCode} {t : ℝ} (ht : t ∈ realRoots c.1)
    (d : I → Scalar) (w : Option I → Word I Scalar)
    (nonneg : ∀ i, 0 ≤ (d i).eval (fun _ => t)) (is : List I) :
    ∃ j, (stitch c d w is).eval t = (w j).eval t ∧
      match j with
      | some i => 0 < (d i).eval (fun _ => t)
      | none => ∀ i ∈ is, (d i).eval (fun _ => t) = 0 := by
  induction is with
  | nil => exact ⟨none,rfl,by simp⟩
  | cons i is ih =>
    rw [stitch]
    by_cases h : (d i).eval (fun _ => t) = 0
    · rw [blend_zero (g := d i * inverse c (d i)) (t := t)
        (by rw [Expr.eval_mul,h,zero_mul])]
      obtain ⟨j,e,ok⟩ := ih
      refine ⟨j,e,?_⟩
      cases j with
      | some k => exact ok
      | none =>
        intro k m
        rcases List.mem_cons.mp m with rfl|m
        · exact h
        exact ok k m
    refine ⟨some i,blend_one ?_ _ _,lt_of_le_of_ne (nonneg i) (Ne.symm h)⟩
    rw [Expr.eval_mul,inverse_all (c := c) ht,mul_inv_cancel₀ h]

assert_kernel_only blend_one
assert_kernel_only blend_zero
assert_kernel_only stitch_spec
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
