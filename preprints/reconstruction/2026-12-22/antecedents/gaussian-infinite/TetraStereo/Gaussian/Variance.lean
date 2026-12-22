import Mathlib.Data.Real.Archimedean
import Mathlib.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Independence from a sequence of fresh cuts

A monotone modular rank need not be a measure. The proof only uses zero
distributivity defect of a single cut against two terms omitting its index.
Splitting the centered second moment at that cut gives monotonicity on
terms omitting the indices counted so far. A scalar upper bound replaces
the rank of a top element.
-/

noncomputable section
namespace Gaussian.Variance
variable {L : Type*} [Lattice L]

/-- `I n A` means that the construction of `A` omits the index `n`. -/
structure Fresh (d : L → ℝ) (U : ℕ → L) (I : ℕ → L → Prop) : Prop where
  other : ∀ {n i}, i ≠ n → I n (U i)
  meet : ∀ {n A B}, I n A → I n B → I n (A ⊓ B)
  join : ∀ {n A B}, I n A → I n B → I n (A ⊔ B)
  distribute : ∀ {n A B}, I n A → I n B →
    d (U n ⊓ (A ⊔ B)) = d ((U n ⊓ A) ⊔ (U n ⊓ B))

variable (d : L → ℝ) (U : ℕ → L)

/-- First moment of the count on a term. -/
def first (A : L) : ℕ → ℝ
  | 0 => 0
  | n+1 => first A n + d (A ⊓ U n)

/-- Second moment of the count shifted by the real number `b`. -/
def square (A : L) (b : ℝ) : ℕ → ℝ
  | 0 => b^2 * d A
  | n+1 => square A b n + (1-2*b) * d (A ⊓ U n) + 2 * first d U (A ⊓ U n) n

variable {d U} {I : ℕ → L → Prop} {p q : ℝ} {S : L}

lemma first_const (n : ℕ) (h : ∀ i < n, d (S ⊓ U i) = q) :
    first d U S n = n * q := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [first, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n),
      Nat.cast_succ]
    ring

lemma shift (d : L → ℝ) (U : ℕ → L) (A : L) (b t : ℝ) (n : ℕ) :
    square d U A (b+t) n =
      square d U A b n + (2*b*t+t^2) * d A - 2*t * first d U A n := by
  induction n with
  | zero => simp only [square, first]; ring
  | succ n ih => simp only [square, first, ih]; ring

private lemma first_add {X Y Z W : L} {n : ℕ}
    (h : ∀ i < n, d (X ⊓ U i) + d (Y ⊓ U i) = d (Z ⊓ U i) + d (W ⊓ U i)) :
    first d U X n + first d U Y n = first d U Z n + first d U W n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [first]
    linarith only [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma square_add {X Y Z W : L} (b : ℝ) {n : ℕ}
    (h : d X + d Y = d Z + d W)
    (h₁ : ∀ i < n, d (X ⊓ U i) + d (Y ⊓ U i) = d (Z ⊓ U i) + d (W ⊓ U i))
    (h₂ : ∀ i < n, ∀ j < i,
      d (X ⊓ U i ⊓ U j) + d (Y ⊓ U i ⊓ U j) =
      d (Z ⊓ U i ⊓ U j) + d (W ⊓ U i ⊓ U j)) :
    square d U X b n + square d U Y b n = square d U Z b n + square d U W b n := by
  induction n with
  | zero => simp only [square]; linear_combination b^2 * h
  | succ n ih =>
    have prev := ih (fun i hi => h₁ i (Nat.lt_succ_of_lt hi))
      (fun i hi => h₂ i (Nat.lt_succ_of_lt hi))
    have e := first_add (h₂ n (Nat.lt_succ_self n))
    simp only [square]
    linear_combination prev + (1-2*b) * h₁ n (Nat.lt_succ_self n) + 2 * e

variable (fresh : Fresh d U I)
    (modular : ∀ A B, d (A ⊔ B) + d (A ⊓ B) = d A + d B)

include fresh modular

private lemma restricted {n : ℕ} {A B : L} (ha : I n A) (hb : I n B) :
    d ((A ⊔ U n) ⊓ B) + d ((A ⊓ U n) ⊓ B) = d (A ⊓ B) + d (U n ⊓ B) := by
  have e := modular (U n) (A ⊔ B)
  rw [fresh.distribute ha hb, sup_left_comm, ← sup_assoc] at e
  have f := modular (U n ⊓ A) (U n ⊓ B)
  have eq : (U n ⊓ A) ⊓ (U n ⊓ B) = (A ⊓ U n) ⊓ B := by
    rw [← inf_assoc, inf_eq_left.mpr inf_le_left, inf_comm (U n) A]
  rw [eq] at f
  have g := modular A (U n)
  rw [inf_comm A] at g
  linarith only [e, f, g, modular A B, modular (A ⊔ U n) B]

/-- The exact splitting formula holds even without a complement operation. -/
theorem split {n : ℕ} {A : L} (ha : I n A) (b : ℝ) :
    square d U A b (n+1) =
      square d U (A ⊓ U n) (b-1) n + square d U (A ⊔ U n) b n - square d U (U n) b n := by
  have e := square_add (U := U) b (n := n) (modular A (U n))
    (fun i hi => restricted fresh modular ha (fresh.other hi.ne))
    (fun i hi j hj => by
      simpa only [inf_assoc] using restricted fresh modular ha (fresh.meet (fresh.other hi.ne)
        (fresh.other (hj.trans hi).ne)))
  rw [square, sub_eq_add_neg b, shift]
  linear_combination -e

variable (mono : Monotone d)
include mono

/-- Counting the first `n` cuts yields a monotone square on terms omitting them. -/
theorem square_mono {n : ℕ} {A B : L}
    (ha : ∀ i < n, I i A) (hb : ∀ i < n, I i B) (hle : A ≤ B) (b : ℝ) :
    square d U A b n ≤ square d U B b n := by
  induction n generalizing A B b with
  | zero => exact mul_le_mul_of_nonneg_left (mono hle) (sq_nonneg b)
  | succ n ih =>
    rw [split fresh modular (ha n (Nat.lt_succ_self n)),
      split fresh modular (hb n (Nat.lt_succ_self n))]
    apply sub_le_sub_right
    exact add_le_add
      (ih (fun i hi => fresh.meet (ha i (Nat.lt_succ_of_lt hi)) (fresh.other hi.ne'))
        (fun i hi => fresh.meet (hb i (Nat.lt_succ_of_lt hi)) (fresh.other hi.ne'))
        (inf_le_inf hle le_rfl) _)
      (ih (fun i hi => fresh.join (ha i (Nat.lt_succ_of_lt hi)) (fresh.other hi.ne'))
        (fun i hi => fresh.join (hb i (Nat.lt_succ_of_lt hi)) (fresh.other hi.ne'))
        (sup_le_sup hle le_rfl) _)

variable (nonneg : ∀ A, 0 ≤ d A) (mass : ∀ A, d A ≤ 1)
    (unit : ∀ i, d (U i) = p)
    (pair : ∀ i j, i ≠ j → d (U i ⊓ U j) = p^2)

include nonneg in
theorem square_nonneg {n : ℕ} {A : L} (ha : ∀ i < n, I i A) (b : ℝ) :
    0 ≤ square d U A b n := by
  induction n generalizing A b with
  | zero => exact mul_nonneg (sq_nonneg b) (nonneg A)
  | succ n ih =>
    rw [split fresh modular (ha n (Nat.lt_succ_self n))]
    have h₁ := ih (A := A ⊓ U n)
      (fun i hi => fresh.meet (ha i (Nat.lt_succ_of_lt hi)) (fresh.other hi.ne')) (b-1)
    have h₂ := square_mono fresh modular mono (A := U n) (B := A ⊔ U n) (n := n)
      (fun i hi => fresh.other hi.ne')
      (fun i hi => fresh.join (ha i (Nat.lt_succ_of_lt hi)) (fresh.other hi.ne'))
      le_sup_right b
    linarith only [h₁, h₂]

include mass unit pair

/-- Bound by the second moment of a count with the prescribed pair law. -/
theorem square_le {n : ℕ} {A : L} (ha : ∀ i < n, I i A) (b : ℝ) :
    square d U A b n ≤ n * p * (1-p) + (n * p - b)^2 := by
  induction n generalizing A b with
  | zero =>
    simpa [square] using mul_le_mul_of_nonneg_left (mass A) (sq_nonneg b)
  | succ n ih =>
    rw [split fresh modular (ha n (Nat.lt_succ_self n)), Nat.cast_succ]
    have h₁ := ih (A := A ⊔ U n)
      (fun i hi => fresh.join (ha i (Nat.lt_succ_of_lt hi)) (fresh.other hi.ne')) b
    have h₂ := square_mono fresh modular mono (A := A ⊓ U n) (B := U n) (n := n)
      (fun i hi => fresh.meet (ha i (Nat.lt_succ_of_lt hi)) (fresh.other hi.ne'))
      (fun i hi => fresh.other hi.ne') inf_le_right (b-1)
    have e := shift d U (U n) b (-1) n
    rw [← sub_eq_add_neg, unit n, first_const n (fun i hi => pair n i hi.ne')] at e
    linarith only [h₁, h₂, e]

variable (hs : ∀ i, I i S) (joint : ∀ i, d (S ⊓ U i) = q)
include nonneg hs joint

/-- A common covariance against the first `n` cuts costs at least `n` times
its square in the variance of one cut. -/
theorem variance_bound (n : ℕ) :
    n * (q - p * d S)^2 ≤ p * (1-p) := by
  by_cases hn : n = 0
  · subst n
    have hp := nonneg (U 0)
    have hle := mass (U 0)
    rw [unit] at hp hle
    simpa using mul_nonneg hp (sub_nonneg.mpr hle)
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let t : ℝ := n * (q - p * d S)
  have h₁ := square_nonneg fresh modular mono nonneg (n := n)
    (fun i _ => hs i) (n * p + t)
  have h₂ := square_le fresh modular mono mass unit pair (n := n) (fun i _ => hs i) (n * p)
  rw [shift, first_const n (fun i _ => joint i)] at h₁
  have h₃ := mul_le_mul_of_nonneg_left (mass S) (sq_nonneg t)
  apply le_of_mul_le_mul_left _ hpos
  dsimp only [t] at h₁ h₃
  linarith only [h₁, h₂, h₃]

/-- Every joint rank with the fixed term equals the product rank. -/
theorem independence : q = p * d S := by
  by_contra h
  have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  obtain ⟨n, hn⟩ := exists_nat_gt (p * (1-p) / (q - p * d S)^2)
  exact ((div_lt_iff₀ hpos).mp hn).not_ge
    (variance_bound fresh modular mono nonneg mass unit pair hs joint n)

#print axioms split
#print axioms square_mono
#print axioms square_nonneg
#print axioms square_le
#print axioms variance_bound
#print axioms independence
end Gaussian.Variance
