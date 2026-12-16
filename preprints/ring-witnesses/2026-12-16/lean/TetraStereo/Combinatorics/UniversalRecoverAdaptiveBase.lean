import TetraStereo.Combinatorics.UniversalRecoverComparable

/-!
# Deterministic adaptive reading with substitutions and erasures

The newest reply is the head of the list. A strategy chooses a registered
site using only replies to earlier queries. Queries may be repeated.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive

abbrev Strategy := List (Option Bool) → ℕ

def lies (P : Strategy) (x : ℕ → Bool) : List (Option Bool) → ℕ
  | [] => 0
  | b :: t => lies P x t + if b = some (!(x (P t))) then 1 else 0

def missing : List (Option Bool) → ℕ
  | [] => 0
  | b :: t => missing t + if b = none then 1 else 0

def Fits (P : Strategy) (e s : ℕ) (x : ℕ → Bool) (t : List (Option Bool)) :=
  lies P x t ≤ e ∧ missing t ≤ s

def Identifies (P : Strategy) (e s m p q : ℕ) : Prop :=
  ∀ (t : List (Option Bool)) (x y : ℕ → Bool), t.length = m →
    Primitive p x → Primitive q y → Fits P e s x t → Fits P e s y t → False

end TetraStereo.Combinatorics.Universal.Recover.Adaptive
