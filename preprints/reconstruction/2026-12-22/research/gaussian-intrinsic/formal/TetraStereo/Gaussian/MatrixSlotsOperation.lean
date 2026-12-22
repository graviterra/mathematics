import TetraStereo.Gaussian.MatrixSlotsStage
import TetraStereo.Gaussian.ShearFrames

/-!
# Graviterra — prefix matrix operations on the function quotient

The same partial row selection acts separately on every frame.
Finite identities holding from some depth onward are literal
identities of additive endomorphisms on the given quotient.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear Hat Filter

abbrev Family := (n : ℕ) → Mask (Bits (depth n))

theorem available (n : ℕ) : depth n ≤ slots n := by
  have h := le_self_pow₀ (show (1:ℕ) ≤ n+1 from Nat.succ_pos n) (by decide : (4:ℕ) ≠ 0)
  exact h.trans (Nat.le_mul_of_pos_left _ (by decide))

def single (f : Family) (n : ℕ) : AddMonoid.End (Core n) := slotMap (available n) (f n)

theorem lift_agree (S : Hat.System) {A B : Operators S}
    (h : ∀ᶠ n in atTop, A n = B n) : liftEnd S A = liftEnd S B := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := onto S y
  rw [liftEnd_apply,liftEnd_apply,realizes_eq]
  unfold Tiny
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [h.filter_mono S.cofinal] with n hn
  simp [cost,hn,size]

lemma lifted_mul {S : Hat.System} (T U V : Operators S) (e : ∀ n, T n * U n = V n) :
    liftEnd S T * liftEnd S U = liftEnd S V := by
  rw [← map_mul,show T*U = V from funext e]

lemma lifted_add {S : Hat.System} (T U V : Operators S) (e : ∀ n, T n = U n + V n) :
    liftEnd S T = liftEnd S U + liftEnd S V := by
  rw [← map_add,show T = U+V from funext e]

lemma disjoint {N m : ℕ} (h : N ≤ m) (f g : Mask (Bits N))
    (e : ∀ p, f p = none ∨ g p = none) :
    slotMap h (fun p => (f p).orElse (fun _ => g p)) = slotMap h f + slotMap h g := by
  apply AddMonoidHom.ext
  intro x
  apply (group h).injective
  rw [AddMonoidHom.add_apply,map_add,group_slotMap,group_slotMap,group_slotMap]
  funext p
  simp only [Pi.add_apply,Mask.apply]
  rcases e p with hf|hg
  · simp [hf,Mask.lookup]
  cases hf : f p <;> simp [hg,Mask.lookup]

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)

def ops (f : Family) : Operators (gaussian I u hu) := fun n => repeatFrame I (single f n)

def operation (f : Family) : AddMonoid.End (Space (gaussian I u hu)) :=
  liftEnd (gaussian I u hu) (ops I u hu f)

theorem operation_mul (f g : Family) :
    operation I u hu f * operation I u hu g =
    operation I u hu (fun n p => (f n p).bind (g n)) := by
  apply lifted_mul
  intro n
  exact congrArg (repeatFrame I) (slotMap_mul (available n) (f n) (g n))

theorem operation_one : operation I u hu (fun _ => some) = 1 := by
  unfold operation
  rw [← map_one (liftEnd _)]
  apply congrArg (liftEnd _)
  funext n
  change repeatFrame I (slotMap (available n) some) = 1
  rw [slotMap_one,map_one]

theorem operation_zero : operation I u hu (fun _ _ => none) = 0 := by
  unfold operation
  rw [← map_zero (liftEnd _)]
  apply congrArg (liftEnd _)
  funext n
  change repeatFrame I (slotMap (available n) (fun _ => none)) = 0
  rw [slotMap_zero,map_zero]

theorem operation_eventually {f g : Family} (e : ∀ᶠ n in atTop, f n = g n) :
    operation I u hu f = operation I u hu g := by
  apply lift_agree
  filter_upwards [e] with n hn
  exact congrArg (fun m => repeatFrame I (slotMap (available n) m)) hn

theorem operation_disjoint_sum (f g : Family)
    (h : ∀ n p, f n p = none ∨ g n p = none) :
    operation I u hu (fun n p => (f n p).orElse (fun _ => g n p)) =
    operation I u hu f + operation I u hu g := by
  apply lifted_add
  intro n
  exact congrArg (repeatFrame I) (disjoint (available n) (f n) (g n) (h n))

#print axioms lift_agree
#print axioms operation_mul
#print axioms operation_one
#print axioms operation_zero
#print axioms operation_eventually
#print axioms operation_disjoint_sum

end Graviterra.MatrixSlots
