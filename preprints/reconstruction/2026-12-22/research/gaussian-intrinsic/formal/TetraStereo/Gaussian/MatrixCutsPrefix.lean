import TetraStereo.Gaussian.ShearCuts
import TetraStereo.Gaussian.ShearFrames

/-!
# Graviterra — operators supported on a fixed prefix of tensor slots

Each output reads an input with the same suffix or returns zero.
Crucially the choice of source prefix and the decision to return zero
depend only on the output prefix. An arbitrary suffix-controlled rule
would not justify the argument through changes of frame.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear

def FirstAt {N m : ℕ} (h : N ≤ m) (A : AddMonoid.End (Stage N m)) : Prop :=
  ∃ g : Word N → Option (Word N), ∀ (x : Stage N m) (w : Word m),
    read N m (A x) w = match g (fun i => w (Fin.castLE h i)) with
      | none => 0
      | some w' => read N m x (fun j => if hj : j.val < N then w' ⟨j.val,hj⟩ else w j)

theorem room (n : ℕ) : depth n ≤ slots n := by
  have h := le_self_pow₀ (show (1:ℕ) ≤ n+1 from Nat.succ_pos n) (by decide : (4:ℕ) ≠ 0)
  exact h.trans (Nat.le_mul_of_pos_left _ (by decide))

end Graviterra.MatrixCuts

#print axioms Graviterra.MatrixCuts.room
