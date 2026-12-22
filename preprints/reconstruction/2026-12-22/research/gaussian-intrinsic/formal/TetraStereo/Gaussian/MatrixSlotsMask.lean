import Mathlib.Algebra.Module.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Graviterra — partial reindexings as additive operators

A row either copies one source row or is zero. Following one
partial row choice by another models multiplication in the order
used for endomorphisms. The laws are independent of the coefficient
group in a row.
-/

noncomputable section
namespace Graviterra.MatrixSlots

abbrev Bits (b : ℕ) := Fin b → Bool
abbrev Mask (P : Type) := P → Option P

namespace Mask
variable {P : Type} {V : Type} [AddCommGroup V]

def lookup (x : P → V) : Option P → V
  | none => 0
  | some i => x i

def action (V : Type) [AddCommGroup V] (f : Mask P) : AddMonoid.End (P → V) where
  toFun x i := lookup x (f i)
  map_zero' := by funext i; cases f i <;> rfl
  map_add' x y := by
    funext i
    change lookup (x+y) (f i) = lookup x (f i) + lookup y (f i)
    cases f i <;> simp [lookup]

lemma apply (f : Mask P) (x : P → V) (p : P) :
    action V f x p = lookup x (f p) := rfl

variable (V)

theorem mul (f g : Mask P) :
    action V f * action V g = action V (fun p => (f p).bind g) := by
  refine AddMonoidHom.ext fun x => funext fun p => ?_
  change lookup (action V g x) (f p) = lookup x ((f p).bind g)
  cases f p <;> rfl

theorem one : action V (some : Mask P) = 1 := rfl

theorem zero : action V (fun _ : P => none) = 0 := rfl

end Mask

#print axioms Mask.mul
#print axioms Mask.one
#print axioms Mask.zero

end Graviterra.MatrixSlots
