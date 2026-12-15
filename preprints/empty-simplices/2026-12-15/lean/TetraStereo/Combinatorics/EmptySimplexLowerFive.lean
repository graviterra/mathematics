import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import TetraStereo.KernelOnly

/-!
# The two numerator distributions at prime five

Columns are in the order of the integer vertex file. For each of the
25 messages count one residue, with exponent given by its height.
The first two columns are the coordinate basis in both matrices.
-/

namespace EmptySimplexFive

open Finset

abbrev Matrix := Fin 15 → ZMod 5 × ZMod 5

/-- Three residual vectors and one opposite pair per direction. -/
def standard : Matrix :=
  ![(1,0), (0,1), (4,4), (1,0), (0,1),
    (1,1), (1,2), (1,3), (1,4), (4,0),
    (0,4), (4,4), (4,3), (4,2), (4,1)]

/-- The affine line X + Y = 1, then one opposite pair for each of its points. -/
def exceptional : Matrix :=
  ![(1,0), (0,1), (2,4), (3,3), (4,2),
    (1,0), (0,1), (2,4), (3,3), (4,2),
    (4,0), (0,4), (3,1), (2,2), (1,3)]

def weight (G : Matrix) (x y : ZMod 5) : ℕ :=
  ∑ i, (x * (G i).1 + y * (G i).2).val

def coefficient (G : Matrix) (j : ℕ) : ℕ :=
  #{z : ZMod 5 × ZMod 5 | weight G z.1 z.2 = 5 * j}

def regularCount (j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 6 then 18 else if j = 7 then 6 else 0

def exceptionalCount (j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 6 then 21 else if 7 ≤ j ∧ j ≤ 9 then 1 else 0

set_option maxHeartbeats 1600000 in
theorem standard_rows :
    (∀ x y, x ≠ 0 ∨ y ≠ 0 → 6*5 ≤ weight standard x y) ∧
    (∀ x y : ZMod 5, (∑ i, (x * (standard i).1 + y * (standard i).2)) = 0) ∧
    (∀ x y, weight standard x y ≤ 45) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem exceptional_rows :
    (∀ x y, x ≠ 0 ∨ y ≠ 0 → 6*5 ≤ weight exceptional x y) ∧
    (∀ x y : ZMod 5, (∑ i, (x * (exceptional i).1 + y * (exceptional i).2)) = 0) ∧
    (∀ x y, weight exceptional x y ≤ 45) := by
  decide +kernel

private theorem coefficient_zero {G : Matrix} {j : ℕ}
    (h : ∀ x y, weight G x y ≤ 45) (hj : 10 ≤ j) :
    coefficient G j = 0 := by
  unfold coefficient
  rw [card_eq_zero, filter_eq_empty_iff]
  intro z _
  have := h z.1 z.2
  omega

set_option maxHeartbeats 2500000 in
theorem standard_numerator (j : ℕ) :
    coefficient standard j = regularCount j := by
  by_cases hj : j < 10
  · have hs : ∀ i : Fin 10, coefficient standard i.val = regularCount i.val := by
      decide +kernel
    exact hs ⟨j,hj⟩
  · rw [coefficient_zero standard_rows.2.2 (by omega)]
    unfold regularCount
    split_ifs <;> omega

set_option maxHeartbeats 2500000 in
theorem exceptional_numerator (j : ℕ) :
    coefficient exceptional j = exceptionalCount j := by
  by_cases hj : j < 10
  · have hs : ∀ i : Fin 10, coefficient exceptional i.val = exceptionalCount i.val := by
      decide +kernel
    exact hs ⟨j,hj⟩
  · rw [coefficient_zero exceptional_rows.2.2 (by omega)]
    unfold exceptionalCount
    split_ifs <;> omega

assert_kernel_only standard_rows
assert_kernel_only exceptional_rows
assert_kernel_only standard_numerator
assert_kernel_only exceptional_numerator


/-- The coefficient of z^m after multiplying the residue numerator by (1-z)^(-15). -/
def seriesTerm (G : Matrix) (m : ℕ) : ℕ :=
  ∑ j ∈ range (m+1), coefficient G j * (m-j+14).choose 14

theorem same_before_six {m : ℕ} (hm : m < 6) :
    seriesTerm standard m = seriesTerm exceptional m := by
  apply sum_congr rfl
  intro j hj
  replace hj := mem_range.mp hj
  rw [standard_numerator, exceptional_numerator]
  have h : regularCount j = exceptionalCount j := by
    unfold regularCount exceptionalCount
    split_ifs <;> omega
  rw [h]

set_option maxHeartbeats 2500000 in
theorem sixth_counts :
    seriesTerm standard 6 = 38778 ∧ seriesTerm exceptional 6 = 38781 := by
  unfold seriesTerm
  simp only [standard_numerator, exceptional_numerator]
  decide +kernel

assert_kernel_only same_before_six
assert_kernel_only sixth_counts

end EmptySimplexFive
