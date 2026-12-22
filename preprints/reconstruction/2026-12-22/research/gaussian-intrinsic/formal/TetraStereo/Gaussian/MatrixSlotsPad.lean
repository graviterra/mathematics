import TetraStereo.Gaussian.MatrixSlotsLens
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Graviterra — matrix units on all complete blocks

The powers of two need not be divisible by the prescribed matrix
sizes. Incomplete rows are killed by every matrix entry. The sum
of diagonal entries misses exactly the projection onto those rows.
-/

noncomputable section
namespace Graviterra.MatrixSlots

variable {X P Y : Type} (e : P ≃ X ⊕ Y)

def pad (f : Mask X) (p : P) : Option P :=
  match e p with
  | .inl x => (f x).map (fun z => e.symm (.inl z))
  | .inr _ => none

theorem pad_left (f : Mask X) (x : X) :
    pad e f (e.symm (.inl x)) = (f x).map (fun z => e.symm (.inl z)) := by
  simp [pad]

theorem pad_right (f : Mask X) (y : Y) :
    pad e f (e.symm (.inr y)) = none := by simp [pad]

theorem pad_mul (f g : Mask X) (p : P) :
    (pad e f p).bind (pad e g) = pad e (fun x => (f x).bind g) p := by
  obtain ⟨x,rfl⟩ := e.symm.surjective p
  cases x with
  | inl x =>
    rw [pad_left,pad_left]
    cases h : f x with
    | none => rfl
    | some z => exact pad_left e g z
  | inr y => rw [pad_right,pad_right]; rfl

variable {m n : ℕ} (D : Digit X n) (E : Digit X m)

theorem pad_product (i j k l : Fin n) (p : P) :
    (pad e (D.entry i j) p).bind (pad e (D.entry k l)) =
      if j = k then pad e (D.entry i l) p else none := by
  rw [pad_mul]
  by_cases h : j = k
  · simp only [D.product,h,if_true]
  simp only [D.product,h,if_false]
  unfold pad
  cases e p <;> rfl

theorem pad_commute (h : D.Independent E) (i j : Fin n) (k l : Fin m) (p : P) :
    (pad e (D.entry i j) p).bind (pad e (E.entry k l)) =
      (pad e (E.entry k l) p).bind (pad e (D.entry i j)) := by
  rw [pad_mul,pad_mul]
  exact congrArg (fun f => pad e f p) (funext (D.commute E h i j k l))

variable [Fintype Y]

def discarded : Finset P :=
  Finset.univ.map ⟨fun y => e.symm (Sum.inr y),e.symm.injective.comp Sum.inr_injective⟩

theorem discarded_count : (discarded e).card = Fintype.card Y := by
  rw [discarded,Finset.card_map,Finset.card_univ]

lemma left_kept (x : X) : e.symm (.inl x) ∉ discarded e := by
  intro h
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp h
  exact Sum.inr_ne_inl (e.symm.injective hy)

lemma right_dropped (y : Y) : e.symm (.inr y) ∈ discarded e :=
  Finset.mem_map.mpr ⟨y,Finset.mem_univ _,rfl⟩

theorem pad_complete [DecidableEq P] {V : Type} [AddCommGroup V] (x : P → V) (p : P) :
    (∑ i, Mask.lookup x (pad e (D.entry i i) p)) +
      (if p ∈ discarded e then x p else 0) = x p := by
  obtain ⟨u,rfl⟩ := e.symm.surjective p
  cases u with
  | inr y => simp [pad_right,Mask.lookup,right_dropped]
  | inl z =>
    rw [if_neg (left_kept e z),add_zero,Finset.sum_eq_single (D.get z)]
    · rw [pad_left,D.diagonal,if_pos rfl]; rfl
    · intro b _ ne
      rw [pad_left,D.diagonal,if_neg (Ne.symm ne)]
      rfl
    simp

#print axioms pad_product
#print axioms pad_commute
#print axioms discarded_count
#print axioms pad_complete

end Graviterra.MatrixSlots
