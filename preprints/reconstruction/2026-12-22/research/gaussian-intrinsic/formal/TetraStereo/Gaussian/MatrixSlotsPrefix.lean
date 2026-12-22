import TetraStereo.Gaussian.MatrixSlotsMask
import TetraStereo.Gaussian.ShearBasis
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Graviterra — the multiplicity coordinates on the actual exterior alphabet

Retain the first bit of each of the first N tensor slots. Every
choice of those N bits has the same complementary coordinate set.
Reading the tensor module in this order gives a literal additive
equivalence, at every finite depth.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear
variable {N m : ℕ} (h : N ≤ m)

def headBits (w : Word m) : Bits N := fun i => (w (Fin.castLE h i)).1

def fill (b : Bits N) (w : Word m) : Word m :=
  fun i => if hi : i.val < N then (b ⟨i.val,hi⟩,(w i).2) else w i

@[simp] lemma head_fill (b : Bits N) (w : Word m) : headBits h (fill b w) = b := by
  funext i
  unfold headBits fill
  rw [dif_pos (show (Fin.castLE h i).val < N from i.isLt)]
  rfl

@[simp] lemma fill_twice (a b : Bits N) (w : Word m) :
    fill a (fill b w) = fill a w := by
  funext i
  unfold fill
  split <;> rfl

@[simp] lemma fill_head (w : Word m) : fill (headBits h w) w = w := by
  funext i
  unfold fill
  split <;> rfl

def Residual := {w : Word m // headBits h w = fun _ => false}

instance residualFinite : Finite (Residual h) :=
  inferInstanceAs (Finite {w : Word m // headBits h w = fun _ => false})

def residual (w : Word m) : Residual h := ⟨fill (fun _ : Fin N => false) w,head_fill h _ _⟩

@[simp] lemma residual_fill (b : Bits N) (w : Word m) :
    residual h (fill b w) = residual h w :=
  Subtype.ext (fill_twice (fun _ : Fin N => false) b w)

@[simp] lemma residual_val (w : Residual h) : residual h w.val = w := by
  apply Subtype.ext
  change fill (fun _ : Fin N => false) w.val = w.val
  exact (congrArg (fun b => fill b w.val) w.property.symm).trans (fill_head h _)

def split : Word m ≃ Bits N × Residual h where
  toFun w := (headBits h w,residual h w)
  invFun z := fill z.1 z.2.val
  left_inv w := (fill_twice ..).trans (fill_head h w)
  right_inv z := Prod.ext (head_fill h z.1 z.2.val)
    ((residual_fill h z.1 z.2.val).trans (residual_val h z.2))

abbrev Block (h : N ≤ m) := Residual h → R N

def group : Stage N m ≃+ (Bits N → Block h) where
  toFun x b w := read N m x (fill b w.val)
  invFun y := Function.surjInv (read_bijective N m).2
    (fun w => y (headBits h w) (residual h w))
  left_inv x := by
    apply read_injective
    rw [Function.rightInverse_surjInv (read_bijective N m).2]
    funext w
    exact congrArg (read N m x) ((fill_twice ..).trans (fill_head h w))
  right_inv y := by
    funext b w
    change read N m (Function.surjInv (read_bijective N m).2
      (fun z => y (headBits h z) (residual h z))) (fill b w.val) = y b w
    rw [Function.rightInverse_surjInv (read_bijective N m).2]
    simp only [head_fill,residual_fill,residual_val]
  map_add' x y := by funext b w; exact congrFun (map_add (read N m) x y) _

theorem group_apply (x : Stage N m) (b : Bits N) (w : Residual h) :
    group h x b w = read N m x (fill b w.val) := rfl

theorem group_read (x : Stage N m) (w : Word m) :
    group h x (headBits h w) (residual h w) = read N m x w :=
  congrArg (read N m x) ((fill_twice ..).trans (fill_head h w))

theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

#print axioms head_fill
#print axioms fill_head
#print axioms split
#print axioms group
#print axioms group_read
#print axioms bits_card

end Graviterra.MatrixSlots
