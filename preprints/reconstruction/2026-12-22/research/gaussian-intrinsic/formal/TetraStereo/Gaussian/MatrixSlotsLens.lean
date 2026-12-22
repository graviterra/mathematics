import TetraStereo.Gaussian.MatrixSlotsMask
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Graviterra — matrix units from independent finite coordinates

A coordinate of size d provides the elementary d by d partial row
selections. Reading and writing different coordinates commute. The
row identities are exact and need no linear independence argument.
-/

noncomputable section
namespace Graviterra.MatrixSlots

variable {P : Type} {m n : ℕ}

/-- A coordinate that can be replaced without changing the other data. -/
structure Digit (P : Type) (n : ℕ) where
  get : P → Fin n
  put : P → Fin n → P
  read : ∀ x i, get (put x i) = i
  back : ∀ x, put x (get x) = x
  overwrite : ∀ x i j, put (put x i) j = put x j

namespace Digit
variable (D : Digit P n) (E : Digit P m)

def entry (i j : Fin n) : Mask P :=
  fun p => if D.get p = i then some (D.put p j) else none

theorem diagonal (i : Fin n) (p : P) :
    D.entry i i p = if D.get p = i then some p else none := by
  unfold entry
  split
  · rename_i h; rw [← h,D.back]
  rfl

theorem product (i j k l : Fin n) (p : P) :
    (D.entry i j p).bind (D.entry k l) = if j = k then D.entry i l p else none := by
  by_cases h : D.get p = i
  · by_cases e : j = k <;> simp [entry,h,e,D.read,D.overwrite]
  simp [entry,h]

structure Independent : Prop where
  left : ∀ p j, D.get (E.put p j) = D.get p
  right : ∀ p i, E.get (D.put p i) = E.get p
  exchange : ∀ p i j, E.put (D.put p i) j = D.put (E.put p j) i

theorem commute (h : Independent D E) (i j : Fin n) (k l : Fin m) (p : P) :
    (D.entry i j p).bind (E.entry k l) = (E.entry k l p).bind (D.entry i j) := by
  by_cases e : D.get p = i <;> by_cases g : E.get p = k <;>
    simp [entry,e,g,h.left,h.right,h.exchange]

end Digit

section
variable {J : Type} [DecidableEq J] (d : J → ℕ) (R : Type)
abbrev Tuples (d : J → ℕ) (R : Type) := ((j : J) → Fin (d j)) × R

def coordinate (s : J) : Digit (Tuples d R) (d s) where
  get x := x.1 s
  put x i := (Function.update x.1 s i,x.2)
  read x i := Function.update_self s i x.1
  back x := Prod.ext (Function.update_eq_self s x.1) rfl
  overwrite x i j := Prod.ext
    (Function.update_idem (β := fun l => Fin (d l)) (a := s) i j x.1) rfl

theorem distinct (s t : J) (e : s ≠ t) :
    (coordinate d R s).Independent (coordinate d R t) := by
  constructor
  · intro x j; exact Function.update_of_ne e _ _
  · intro x i; exact Function.update_of_ne e.symm _ _
  intro x i j
  exact Prod.ext (Function.update_comm e _ _ _) rfl

end

#print axioms Digit.diagonal
#print axioms Digit.product
#print axioms Digit.commute
#print axioms coordinate
#print axioms distinct

end Graviterra.MatrixSlots
