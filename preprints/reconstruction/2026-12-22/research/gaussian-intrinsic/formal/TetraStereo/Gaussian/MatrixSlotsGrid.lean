import TetraStereo.Gaussian.MatrixSlotsPad
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Graviterra — a simultaneous finite grid indexed by binary prefixes

At level r each binary word of length r gets a separate coordinate
of each size from 1 through r. Hence distinct sizes commute even
at the same word. All these choices share one discarded remainder.
-/

noncomputable section
namespace Graviterra.MatrixSlots

abbrev Branch := ℕ → Bool
abbrev Axis (r : ℕ) := Bits r × Fin r
def radix {r : ℕ} (s : Axis r) := s.2.val + 1
abbrev Cell (r : ℕ) := (s : Axis r) → Fin (radix s)
def width (r : ℕ) := Fintype.card (Cell r)

theorem width_pos (r : ℕ) : 0 < width r := by
  letI : Nonempty (Cell r) := ⟨fun s => ⟨0,Nat.succ_pos s.2.val⟩⟩
  exact Fintype.card_pos

abbrev Batch (b r : ℕ) := Fin (2^b / width r)
abbrev Wire (b r : ℕ) := Cell r × Batch b r
abbrev Tail (b r : ℕ) := Fin (2^b % width r)

def pack (b r : ℕ) : Bits b ≃ Wire b r ⊕ Tail b r :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.div_add_mod _ _).symm)

def spill (b r : ℕ) := discarded (pack b r)

theorem spill_card (b r : ℕ) : (spill b r).card = 2^b % width r :=
  (discarded_count (pack b r)).trans (Fintype.card_fin _)

def start (r : ℕ) (a : Branch) : Bits r := fun j => a j.val

def place (b r : ℕ) (a : Branch) (k : ℕ) (h : k < r) : Digit (Wire b r) (k+1) :=
  coordinate (J := Axis r) radix (Batch b r) (start r a,⟨k,h⟩)

def token (b r : ℕ) (a : Branch) (k : ℕ) (i j : Fin (k+1)) : Mask (Bits b) :=
  if h : k < r then pad (pack b r) ((place b r a k h).entry i j) else fun _ => none

theorem token_prod (b r : ℕ) (a : Branch) (k : ℕ) (i j l s : Fin (k+1)) (p : Bits b) :
    (token b r a k i j p).bind (token b r a k l s) =
      if j = l then token b r a k i s p else none := by
  by_cases h : k < r
  · simp only [token,dif_pos h]
    exact pad_product _ _ _ _ _ _ _
  simp [token,h]

theorem token_commute (b r : ℕ) (a c : Branch) (k l : ℕ)
    (hne : start r a ≠ start r c ∨ k ≠ l)
    (i j : Fin (k+1)) (s t : Fin (l+1)) (p : Bits b) :
    (token b r a k i j p).bind (token b r c l s t) =
      (token b r c l s t p).bind (token b r a k i j) := by
  by_cases h : k < r
  · by_cases g : l < r
    · have e : (start r a, (⟨k,h⟩ : Fin r)) ≠ (start r c, (⟨l,g⟩ : Fin r)) := by
        intro eq
        exact hne.elim (fun ne => ne (congrArg Prod.fst eq))
          (fun ne => ne (congrArg (fun x => x.2.val) eq))
      simp only [token,dif_pos h,dif_pos g]
      exact pad_commute _ _ _ (distinct radix (Batch b r) _ _ e) i j s t p
    unfold token
    rw [dif_neg g]
    cases (if h : k < r then pad (pack b r) ((place b r a k h).entry i j)
      else fun _ => none) p <;> rfl
  unfold token
  rw [dif_neg h]
  cases (if g : l < r then pad (pack b r) ((place b r c l g).entry s t)
    else fun _ => none) p <;> rfl

theorem token_cover (b r : ℕ) (a : Branch) (k : ℕ) (h : k < r)
    {V : Type} [AddCommGroup V] (x : Bits b → V) (p : Bits b) :
    (∑ i, Mask.lookup x (token b r a k i i p)) +
      (if p ∈ spill b r then x p else 0) = x p := by
  simp only [token,dif_pos h]
  exact pad_complete _ _ x p

#print axioms width_pos
#print axioms pack
#print axioms spill_card
#print axioms token_prod
#print axioms token_commute
#print axioms token_cover

end Graviterra.MatrixSlots
