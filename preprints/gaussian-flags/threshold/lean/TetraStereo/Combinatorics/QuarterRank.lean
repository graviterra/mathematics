import TetraStereo.Combinatorics.QuarterTest
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! Two distinct singleton demands are incompatible with a common
subspace description of the six omitted directions. The singleton
flags themselves need not be subspace scores. -/
namespace Graviterra.QuarterRank
open Module Graviterra.Quarter
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
local notation "U" => Submodule K V

def r (A : U) : ℝ := finrank K ↥A

lemma modular (A B : U) : r (A ⊔ B) + r (A ⊓ B) = r A + r B := by
  unfold r
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B

lemma mono {A B : U} (h : A ≤ B) : r A ≤ r B := by
  unfold r
  exact_mod_cast Submodule.finrank_mono h

/-- Squared norm, before division by the bit rank, of first adding
the flags of P,Q and then the flag of R. -/
def energy (P Q R : U) : ℝ :=
  r P + r Q + r R + 2 * r (P ⊓ Q) +
  2 * (r (R ⊓ (P ⊔ Q)) + r (R ⊓ (P ⊓ Q)))

def total (A B C : U) := energy (A ⊔ B) (A ⊔ C) (B ⊔ C)

theorem formula (A B C : U) (m : ℝ)
    (c : r C = m) (p : r (A ⊔ B) = 2*m)
    (q : r (A ⊔ C) = 2*m) (s : r (B ⊔ C) = 2*m) :
    total A B C = 12*m + 6*r (C ⊓ (A ⊔ B)) := by
  let P := A ⊔ B
  let Q := A ⊔ C
  let R := B ⊔ C
  have h₁ : P ⊔ Q = P ⊔ C := by unfold P Q; simp [sup_comm, sup_left_comm]
  have h₂ : R ⊔ P = P ⊔ C := by unfold P R; simp [sup_comm, sup_left_comm]
  have h₃ : R ⊔ Q = P ⊔ C := by unfold P R Q; simp [sup_comm, sup_left_comm]
  have h₄ : R ⊓ (P ⊔ Q) = R := by
    rw [h₁]; exact inf_of_le_left (sup_le_sup le_sup_right le_rfl)
  have h₅ : (R ⊓ P) ⊔ (R ⊓ Q) = R := by
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    exact sup_le (le_sup_of_le_left (le_inf le_sup_left le_sup_right))
      (le_sup_of_le_right (le_inf le_sup_right le_sup_right))
  have h₆ : (R ⊓ P) ⊓ (R ⊓ Q) = R ⊓ (P ⊓ Q) := by
    rw [← inf_inf_distrib_left]
  have a := modular P Q
  have b := modular R P
  have d := modular R Q
  have e := modular (R ⊓ P) (R ⊓ Q)
  rw [h₁] at a
  rw [h₂] at b
  rw [h₃] at d
  rw [h₅, h₆] at e
  change energy P Q R = 12*m + 6*r (C ⊓ P)
  unfold energy
  rw [h₄]
  change r P = _ at p
  change r Q = _ at q
  change r R = _ at s
  have f := modular P C
  rw [inf_comm] at f
  linarith only [a,b,d,e,f,p,q,s,c]

/-- In passing to a different atom two of the three omissions switch.
The two corresponding pair spans are disjoint. -/
theorem two_atoms (A B A' B' C : U) (m : ℝ)
    (c : r C = m) (p : r (A ⊔ B) = 2*m)
    (q : r (A ⊔ C) = 2*m) (s : r (B ⊔ C) = 2*m)
    (p' : r (A' ⊔ B') = 2*m) (q' : r (A' ⊔ C) = 2*m)
    (s' : r (B' ⊔ C) = 2*m)
    (split : (A ⊔ B) ⊓ (A' ⊔ B') = ⊥) :
    total A B C + total A' B' C ≤ 30*m := by
  rw [formula A B C m c p q s,formula A' B' C m c p' q' s']
  have h := modular (C ⊓ (A ⊔ B)) (C ⊓ (A' ⊔ B'))
  rw [← inf_inf_distrib_left,split,inf_bot_eq] at h
  have z : r (⊥ : U) = 0 := by simp [r]
  have l := mono (show (C ⊓ (A ⊔ B)) ⊔ (C ⊓ (A' ⊔ B')) ≤ C from
    sup_le inf_le_left inf_le_left)
  linarith only [c,h,z,l]

theorem incompatible {F : Type*} (s : Laws F) {T o b b' x y x' y' z : F}
    (h : Test s T o b x y z) (h' : Test s T o b' x' y' z)
    (A B A' B' C : U) (m : ℝ) (pos : 0 < m)
    (c : r C = m) (p : r (A ⊔ B) = 2*m)
    (q : r (A ⊔ C) = 2*m) (u : r (B ⊔ C) = 2*m)
    (p' : r (A' ⊔ B') = 2*m) (q' : r (A' ⊔ C) = 2*m)
    (u' : r (B' ⊔ C) = 2*m)
    (split : (A ⊔ B) ⊓ (A' ⊔ B') = ⊥)
    (law : 2*m*s.pair (triple s x y z) (triple s x y z) = total A B C)
    (law' : 2*m*s.pair (triple s x' y' z) (triple s x' y' z) = total A' B' C) :
    False := by
  have t := mul_lt_mul_of_pos_left (strict_energy s h) pos
  have t' := mul_lt_mul_of_pos_left (strict_energy s h') pos
  linarith only [t,t',law,law',two_atoms A B A' B' C m c p q u p' q' u' split]

end
end Graviterra.QuarterRank
#print axioms Graviterra.QuarterRank.formula
#print axioms Graviterra.QuarterRank.two_atoms
#print axioms Graviterra.QuarterRank.incompatible
