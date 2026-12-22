import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A collision under rational tensor restriction

The even-parity law in four equal blocks and the independent-bit law in
eight unequal blocks both split over a diagonal of size eight. Matrices
here act on the three indices separately and may have signed entries.
-/

namespace Gaussian.Fourier

abbrev Tensor (I : Type) := I → I → I → ℚ

section
variable {I J D : Type} [Fintype I] [Fintype D]

def act (A B C : Matrix J I ℚ) (T : Tensor I) : Tensor J := fun x y z =>
  ∑ u : I × I × I, A x u.1 * B y u.2.1 * C z u.2.2 * T u.1 u.2.1 u.2.2

/-- The source tensor can be taken to the target by three rational matrices. -/
def Restricts (T : Tensor I) (S : Tensor J) : Prop :=
  ∃ A B C : Matrix J I ℚ, act A B C T = S

def cols (X Y Z : Matrix I D ℚ) : Tensor I := fun x y z =>
  ∑ r, X x r * Y y r * Z z r

omit [Fintype I] in
theorem cols_apply (X Y Z : Matrix I D ℚ) (x y z : I) :
    cols X Y Z x y z = ∑ r, X x r * Y y r * Z z r := rfl

theorem act_cols (A B C : Matrix J I ℚ) (X Y Z : Matrix I D ℚ) :
    act A B C (cols X Y Z) = cols (A * X) (B * Y) (C * Z) := by
  funext x y z
  unfold act
  simp only [cols_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Fintype.sum_prod_type_right, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ac_rfl

variable [DecidableEq D]

/-- A nonzero diagonal coefficient is absorbed into the first mode.
The other two modes use the same decoding matrix. -/
theorem from_split (U : Matrix I D ℚ) (L : Matrix D I ℚ) (V : Matrix J D ℚ)
    (w v : D → ℚ) (left : L * U = 1) (hw : ∀ r, w r ≠ 0) :
    Restricts (cols (U * Matrix.diagonal w) U U) (cols (V * Matrix.diagonal v) V V) := by
  let a := fun r => v r / w r
  refine ⟨V * Matrix.diagonal a * L, V * L, V * L, ?_⟩
  have hd : Matrix.diagonal a * Matrix.diagonal w = Matrix.diagonal v := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun r => div_mul_cancel₀ _ (hw r))
  rw [act_cols, Matrix.mul_assoc V L, left, Matrix.mul_one,
    ← Matrix.mul_assoc _ U, Matrix.mul_assoc _ L, left, Matrix.mul_one,
    Matrix.mul_assoc, hd]

end

abbrev PIndex := Fin 4 × Fin 2
abbrev QIndex := Fin 8 × Fin 2

def P : Tensor PIndex := fun x y z =>
  if x.1 = y.1 ∧ x.1 = z.1 ∧ x.2 + y.2 + z.2 = 0 then 1/16 else 0

def weight (r : Fin 8) : ℚ :=
  ![32, 16, 8, 4, 1, 1, 1, 1] r / 64

def Q : Tensor QIndex := fun x y z =>
  if x.1 = y.1 ∧ x.1 = z.1 then weight x.1 / 8 else 0

theorem weight_pos : ∀ r, 0 < weight r := by decide +kernel

theorem weight_sum : ∑ r, weight r = 1 := by
  rw [Fin.sum_univ_eight]
  decide +kernel

theorem P_pair (x y : PIndex) :
    ∑ z, P x y z = if x.1 = y.1 then 1/16 else 0 := by
  have bit : ∀ i j : Fin 2,
      (if i+j+0 = 0 then 1/16 else 0 : ℚ) +
      (if i+j+1 = 0 then 1/16 else 0 : ℚ) = 1/16 := by decide +kernel
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem x.1 (Finset.mem_univ _),
    Fin.sum_univ_two]
  · by_cases h : x.1 = y.1
    · simpa [P, h] using bit x.2 y.2
    · simp [P, h]
  · intro a _ ha
    simp [P, Ne.symm ha]

theorem Q_pair (x y : QIndex) :
    ∑ z, Q x y z = if x.1 = y.1 then weight x.1 / 4 else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem x.1 (Finset.mem_univ _),
    Fin.sum_univ_two]
  · by_cases h : x.1 = y.1
    · simp [Q, h]
      ring
    · simp [Q, h]
  · intro a _ ha
    simp [Q, Ne.symm ha]

theorem P_law : (∀ x y z, 0 ≤ P x y z) ∧ ∑ x, ∑ y, ∑ z, P x y z = 1 := by
  constructor
  · intro x y z
    unfold P
    split <;> norm_num
  · simp_rw [P_pair]
    norm_num [Fintype.sum_prod_type_right]

theorem Q_law : (∀ x y z, 0 ≤ Q x y z) ∧ ∑ x, ∑ y, ∑ z, Q x y z = 1 := by
  constructor
  · intro x y z
    unfold Q
    split
    · exact (div_pos (weight_pos _) (by norm_num)).le
    · exact le_rfl
  · simp_rw [Q_pair]
    norm_num [Fintype.sum_prod_type_right, ← Finset.mul_sum, div_eq_mul_inv,
      ← Finset.sum_mul, weight_sum]

def χ (i j : Fin 2) : ℚ := if i = 1 ∧ j = 1 then -1 else 1

def H : Matrix PIndex PIndex ℚ := Matrix.of fun x r =>
  if x.1 = r.1 then χ x.2 r.2 else 0

def Hinv : Matrix PIndex PIndex ℚ := Matrix.of fun r x => H x r / 2

theorem H_left : Hinv * H = 1 := by
  have bit : ∀ i j : Fin 2, χ 0 i / 2 * χ 0 j + χ 1 i / 2 * χ 1 j =
      if i = j then 1 else 0 := by decide +kernel
  ext ⟨c,i⟩ ⟨d,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem c
    (Finset.mem_univ _), Fin.sum_univ_two]
  · by_cases h : c = d
    · subst d
      simpa [Hinv, H, Matrix.one_apply] using bit i j
    · simp [Hinv, H, h]
  · intro a _ ha
    simp [Hinv, H, ha]

theorem P_split : P = cols (H * Matrix.diagonal (fun _ => 1/32)) H H := by
  have bit : ∀ i j k : Fin 2,
      (if i+j+k = 0 then 1/16 else 0 : ℚ) =
        χ i 0 * (1/32) * χ j 0 * χ k 0 + χ i 1 * (1/32) * χ j 1 * χ k 1 := by decide +kernel
  funext ⟨c,i⟩ ⟨d,j⟩ ⟨e,k⟩
  rw [cols_apply, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem c
    (Finset.mem_univ _), Fin.sum_univ_two]
  · by_cases h : c = d
    · subst d
      by_cases h' : c = e
      · subst e
        simpa [P, H] using bit i j k
      · simp [P, H, h', Ne.symm h']
    · simp [P, H, h, Ne.symm h]
  · intro a _ ha
    simp [H, Ne.symm ha]

def label : PIndex ≃ Fin 8 := finProdFinEquiv

def copyBit : Matrix QIndex PIndex ℚ := Matrix.of fun x r =>
  if x.1 = label r then 1 else 0

def averageBit : Matrix PIndex QIndex ℚ := Matrix.of fun r x => copyBit x r / 2

theorem copy_left : averageBit * copyBit = 1 := by
  ext r s
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem (label r)
    (Finset.mem_univ _), Fin.sum_univ_two]
  · by_cases h : r = s
    · subst s
      norm_num [averageBit, copyBit]
    · simp [averageBit, copyBit, h]
  · intro a _ ha
    simp [averageBit, copyBit, ha]

theorem Q_split :
    Q = cols (copyBit * Matrix.diagonal (fun r => weight (label r) / 8)) copyBit copyBit := by
  funext x y z
  rw [cols_apply, Finset.sum_eq_single_of_mem (label.symm x.1) (Finset.mem_univ _)]
  · by_cases h : x.1 = y.1
    · by_cases h' : x.1 = z.1
      · simp [Q, copyBit, ← h, ← h']
      · simp [Q, copyBit, h', Ne.symm h']
    · simp [Q, copyBit, h, Ne.symm h]
  · intro a _ ha
    have hx : x.1 ≠ label a := fun eq => ha (label.symm_apply_eq.mpr eq).symm
    simp [copyBit, hx]

/-- The unit diagonal on four labels and two characters per label. -/
def diagonal : Tensor PIndex := fun x y z => if x = y ∧ x = z then 1 else 0

theorem diagonal_split :
    diagonal = cols ((1 : Matrix PIndex PIndex ℚ) * Matrix.diagonal (fun _ => 1)) 1 1 := by
  funext x y z
  rw [cols_apply, Matrix.diagonal_one, Matrix.one_mul,
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · by_cases h : x = y
    · subst y
      simp [diagonal, Matrix.one_apply, eq_comm]
    · simp [diagonal, Ne.symm h, h]
  · intro a _ ha
    simp [Ne.symm ha]

theorem common_diagonal :
    (Restricts P diagonal ∧ Restricts diagonal P) ∧
    (Restricts Q diagonal ∧ Restricts diagonal Q) := by
  rw [P_split, Q_split, diagonal_split]
  have id : (1 : Matrix PIndex PIndex ℚ) * 1 = 1 := Matrix.one_mul _
  exact ⟨⟨from_split _ _ _ _ _ H_left (fun _ => by norm_num),
    from_split _ _ _ _ _ id (fun _ => one_ne_zero)⟩,
    ⟨from_split _ _ _ _ _ copy_left (fun r => div_ne_zero (weight_pos _).ne' (by norm_num)),
    from_split _ _ _ _ _ id (fun _ => one_ne_zero)⟩⟩

theorem mutual_restriction : Restricts P Q ∧ Restricts Q P := by
  rw [P_split, Q_split]
  exact ⟨from_split _ _ _ _ _ H_left (fun _ => by norm_num),
    from_split _ _ _ _ _ copy_left (fun r => div_ne_zero (weight_pos _).ne' (by norm_num))⟩

#print axioms weight_pos
#print axioms weight_sum
#print axioms P_pair
#print axioms Q_pair
#print axioms P_law
#print axioms Q_law
#print axioms H_left
#print axioms P_split
#print axioms copy_left
#print axioms Q_split
#print axioms common_diagonal
#print axioms mutual_restriction
end Gaussian.Fourier
