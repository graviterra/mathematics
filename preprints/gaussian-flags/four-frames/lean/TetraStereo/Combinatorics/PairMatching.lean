import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Compressing to a matching annihilates the difference of the two
    diagonal extractions. The bound pays only for the removed positions. -/
namespace Graviterra.PairMatching
open Matrix
noncomputable section
variable {ι α β : Type*} [Fintype ι]

theorem plus (A B : Matrix ι ι ℚ) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem erase [DecidableEq ι] (M : Matrix ι ι ℚ) (bad : ι → Prop)
    [DecidablePred bad] (h : ∀ i j, ¬ bad i → ¬ bad j → M i j = 0) :
    M.rank ≤ 2 * Fintype.card {i // bad i} := by
  let d : ι → ℚ := fun i => if bad i then 1 else 0
  let P := diagonal d
  have hp : P.rank = Fintype.card {i // bad i} := by
    unfold P
    rw [rank_diagonal]
    have eq : (fun i => d i ≠ 0) = bad := by funext i; simp [d]
    exact Fintype.card_congr (Equiv.cast (congrArg Subtype eq))
  have split : M = P*M + (M - P*M)*P := by
    ext i j
    simp only [P,add_apply,sub_apply,diagonal_mul,mul_diagonal]
    by_cases hi : bad i
    · simp [d,hi]
    by_cases hj : bad j
    · simp [d,hi,hj]
    simp [d,hi,hj,h i j hi hj]
  calc
    M.rank = (P*M + (M - P*M)*P).rank := congrArg Matrix.rank split
    _ ≤ (P*M).rank + ((M - P*M)*P).rank := plus _ _
    _ ≤ P.rank + P.rank := Nat.add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _)
    _ = _ := by rw [hp,two_mul]

def keep [DecidableEq α] (a : ι → α) (Z : Matrix ι ι ℚ) :=
  Matrix.of fun i j => if a i = a j then Z i j else 0

theorem matching [DecidableEq ι] [DecidableEq α] [DecidableEq β]
    (a : ι → α) (b : ι → β) (Z : Matrix ι ι ℚ)
    (bad : ι → Prop) [DecidablePred bad]
    (h : ∀ i j, ¬ bad i → ¬ bad j → (a i = a j ↔ b i = b j)) :
    (keep a Z - keep b Z).rank ≤ 2 * Fintype.card {i // bad i} := by
  apply erase
  intro i j hi hj
  simp [keep,h i j hi hj]

/-- With offsets adding to the reference sum, the two possible sums
of fractional parts are d and d+1. Their masses are d and 1-d. -/
theorem nearest (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1) :
    (if d ≤ 1/2 then d else 1-d) = min d (1-d) ∧
    0 ≤ min d (1-d) ∧ min d (1-d) ≤ 1/2 := by
  split
  · rw [min_eq_left (by linarith : d ≤ 1-d)]
    exact ⟨rfl, hd, by linarith⟩
  · rw [min_eq_right (by linarith : 1-d ≤ d)]
    exact ⟨rfl, sub_nonneg.mpr hu, by linarith⟩

/-- Exact discriminant bound for an atom. The conditional matching
estimate before cancellation pays for triples with no atom. -/
theorem ceiling {p : ℝ} (hp : p < 1)
    (movement : (1-p^2)/8 ≤ 2*((1-p)^3/4)) :
    33 ≤ (9-8*p)^2 ∧ p < 407/1000 := by
  have h : 1+p ≤ 4*(1-p)^2 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
    linarith
  have k : 33 ≤ (9-8*p)^2 := by linarith
  refine ⟨k,?_⟩
  by_contra! hi
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ (9/4:ℝ)-p-407/1000 by linarith)]

#print axioms matching
#print axioms nearest
#print axioms ceiling
end
end Graviterra.PairMatching
