import TetraStereo.Combinatorics.AlphabetRectangle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Sqrt

/-! Compare one code with two separate codes. The carrier size is
exactly 2^b, where b is the number of bits in the note. A single
bijection matches the entire visible word outside a controlled set. -/
namespace Graviterra.Alphabet
open Fintype Real
noncomputable section

abbrev Word (D n : ℕ) := Fin n → Fin D
def slack (n : ℕ) := ⌈√(n : ℝ)⌉₊
def bits (D n : ℕ) := ⌈(n : ℝ) * logb 2 D⌉₊ + slack n
def padding (D n : ℕ) := bits D n + bits D n - bits D (n+n)
abbrev Source (D n : ℕ) := Fin (2 ^ bits D n)
abbrev Long (D n : ℕ) := Source D (n+n) × Fin (2 ^ padding D n)

def code {D : ℕ} (hD : 0 < D) (n : ℕ) : Rectangle (Source D n) (Word D n) :=
  Rectangle.pack _ _ (fun _ => ⟨0,hD⟩)

/-- The excess bits above the exact word entropy are between sqrt n
and sqrt n + 2. -/
theorem overhead {D : ℕ} (hD : 0 < D) (n : ℕ) :
    √(n : ℝ) ≤ (bits D n : ℝ) - (n:ℝ) * logb 2 D ∧
    (bits D n : ℝ) - (n:ℝ) * logb 2 D < √(n : ℝ) + 2 := by
  have h : 0 ≤ (n:ℝ) * logb 2 D := mul_nonneg (by positivity)
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast hD))
  unfold bits slack
  rw [Nat.cast_add]
  constructor
  · linarith [Nat.le_ceil ((n:ℝ) * logb 2 D),Nat.le_ceil (√(n:ℝ))]
  · linarith [Nat.ceil_lt_add_one h,Nat.ceil_lt_add_one (sqrt_nonneg (n:ℝ))]

theorem subadd (D n : ℕ) : bits D (n+n) ≤ bits D n + bits D n := by
  have root : √((n+n : ℕ) : ℝ) ≤ √(n:ℝ) + √(n:ℝ) := by
    rw [Nat.cast_add, Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]⟩
  have h : slack (n+n) ≤ slack n + slack n := by
    unfold slack
    rw [Nat.ceil_le]; push_cast; rw [Nat.cast_add] at root
    exact root.trans (add_le_add (Nat.le_ceil _) (Nat.le_ceil _))
  have e : ⌈((n+n : ℕ) : ℝ) * logb 2 D⌉₊ ≤
      ⌈(n : ℝ) * logb 2 D⌉₊ + ⌈(n : ℝ) * logb 2 D⌉₊ := by
    rw [Nat.ceil_le,Nat.cast_add,Nat.cast_add,add_mul]
    exact add_le_add (Nat.le_ceil _) (Nat.le_ceil _)
  unfold bits
  omega

theorem paddingBound {D : ℕ} (hD : 0 < D) (n : ℕ) :
    (padding D n : ℝ) < √(n:ℝ) + 4 := by
  have a := (overhead hD n).2
  have b := (overhead hD (n+n)).1
  have p : √(n:ℝ) ≤ √((n+n:ℕ):ℝ) := sqrt_le_sqrt (by simp)
  unfold padding
  rw [Nat.cast_sub (subadd D n),Nat.cast_add]
  rw [Nat.cast_add,add_mul] at b
  rw [Nat.cast_add] at p
  linarith

theorem capacity {D : ℕ} (hD : 0 < D) (n : ℕ) :
    D ^ n * 2 ^ slack n ≤ 2 ^ bits D n := by
  have l : logb 2 ((D:ℝ)^n) ≤ (⌈(n : ℝ) * logb 2 D⌉₊ : ℝ) := by
    rw [Real.logb_pow]
    exact Nat.le_ceil _
  have p := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < (D:ℝ)^n)).mp l
  rw [Real.rpow_natCast] at p
  unfold bits
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (by exact_mod_cast p)

/-- Integer form of exceptional probability < 2^(-ceil(sqrt n)). -/
theorem lossBound {D : ℕ} (hD : 0 < D) (n : ℕ) :
    (code hD n).loss * 2 ^ slack n < card (Source D n) := by
  rw [code,Rectangle.loss_pack]
  have h := Nat.mod_lt (card (Source D n)) (show 0 < card (Word D n) by
    simp [Word]; exact pow_pos hD _)
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by positivity)) ?_
  simpa [Word,Source] using capacity hD n

/-- The longer word splits into exactly the two contiguous halves. -/
def splitWord (D n : ℕ) : Word D (n+n) ≃ Word D n × Word D n :=
  (Equiv.arrowCongr (finSumFinEquiv (m := n) (n := n)).symm (Equiv.refl (Fin D))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem longSize (D n : ℕ) : card (Long D n) = card (Source D n × Source D n) := by
  simp only [Long, Source,card_prod,card_fin,← pow_add]
  rw [padding, Nat.add_sub_of_le (subadd D n)]

theorem lossPad {D : ℕ} (hD : 0 < D) (n : ℕ) :
    ((code hD (n+n)).pad (2 ^ padding D n)).loss * 2 ^ slack n ≤ card (Long D n) := by
  rw [Rectangle.loss_pad, mul_right_comm]
  have h : slack n ≤ slack (n+n) := Nat.ceil_mono (sqrt_le_sqrt (by simp))
  rw [card_prod, card_fin (2 ^ padding D n)]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)).trans
    (lossBound hD (n+n)).le

theorem lossPair {D : ℕ} (hD : 0 < D) (n : ℕ) :
    ((code hD n).product (code hD n)).loss * 2 ^ slack n ≤
      2 * card (Source D n × Source D n) := by
  have h := Nat.mul_le_mul_right (2 ^ slack n)
    ((code hD n).loss_product (code hD n))
  have e := Nat.mul_le_mul_left (card (Source D n)) (lossBound hD n).le
  rw [card_prod]
  rw [add_mul,mul_assoc] at h
  exact h.trans (by rw [two_mul]; exact Nat.add_le_add e e)

/-- Simultaneously match every column and threshold which is a function
of the visible word. The bound is independent of D and n includes zero. -/
theorem doubling {D : ℕ} (hD : 0 < D) (n : ℕ) :
    ∃ e : Long D n ≃ Source D n × Source D n, ∃ G : Finset (Long D n),
      (card (Long D n) - G.card) * 2 ^ slack n ≤ 2 * card (Long D n) ∧
      ∀ a ∈ G, ((code hD n).read (e a).1, (code hD n).read (e a).2) =
        splitWord D n ((code hD (n+n)).read a.1) := by
  obtain ⟨e,G,hg,hread⟩ := ((code hD (n+n)).pad (2 ^ padding D n)).matchWords
    ((code hD n).product (code hD n)) (longSize D n) (splitWord D n)
  refine ⟨e,G,?_,hread⟩
  have key := lossPair hD n
  rw [← longSize] at key
  have h := lossPad hD n
  have diff : card (Long D n) - G.card =
      max ((code hD (n+n)).pad (2 ^ padding D n)).loss
        ((code hD n).product (code hD n)).loss := by
    rw [← hg, Nat.add_sub_cancel_left]
  rw [diff]
  rcases le_total ((code hD (n+n)).pad (2 ^ padding D n)).loss
      ((code hD n).product (code hD n)).loss with l|l
  · rw [max_eq_right l]; exact key
  · rw [max_eq_left l]; omega

#print axioms overhead
#print axioms paddingBound
#print axioms lossBound
#print axioms doubling
end
end Graviterra.Alphabet
