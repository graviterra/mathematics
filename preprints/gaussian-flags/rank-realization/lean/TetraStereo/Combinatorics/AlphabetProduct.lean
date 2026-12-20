import TetraStereo.Combinatorics.AlphabetDoubling
import Mathlib.Data.Fintype.BigOperators

/-! Independent coding on every coordinate of a finite mixed alphabet.
Every estimate includes the empty product. -/
namespace Graviterra.Alphabet
open Fintype Real
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Rectangle
variable {A W : ι → Type}

/-- Combine the individual encoders, leaving their readings separate. -/
def together (r : ∀ i, Rectangle (A i) (W i)) :
    Rectangle (∀ i, A i) (∀ i, W i) :=
  let E := (Fintype.equivFin (∀ i, Fin (r i).copies)).symm
  { copies := card (∀ i, Fin (r i).copies)
    place := ⟨fun z i => (r i).place (z.1 i, E z.2 i), by
      intro z z' h
      have same (i : ι) := Prod.mk.inj ((r i).place.injective (congrFun h i))
      exact Prod.ext (funext fun i => (same i).1)
        (E.injective (funext fun i => (same i).2))⟩
    read a i := (r i).read (a i)
    decode z := funext fun i => (r i).decode _ }

variable [∀ i, Fintype (A i)] [∀ i, Fintype (W i)]

theorem boundTogether (r : ∀ i, Rectangle (A i) (W i)) (T K : ℕ)
    (h : ∀ i, (r i).loss * T ≤ K * card (A i)) :
    (together r).loss * T ≤ K * card ι * card (∀ i, A i) := by
  let a := fun i => card (W i) * (r i).copies
  let b := fun i => card (A i)
  have aux (s : Finset ι) :
      (∏ i ∈ s, b i) * T ≤ (∏ i ∈ s, a i) * T + K * s.card * (∏ i ∈ s, b i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have eq : a i + (r i).loss = b i := (r i).balance
      have e1 := Nat.mul_le_mul_left (a i) ih
      have e2 := Nat.mul_le_mul_right (∏ j ∈ s, b j) (h i)
      have e3 := Nat.mul_le_mul_right (K * s.card * ∏ j ∈ s, b j)
        (show a i ≤ b i by omega)
      change (r i).loss * T * (∏ j ∈ s, b j) ≤ K * b i * _ at e2
      have e4 := congrArg (fun t => t * (∏ j ∈ s, b j) * T) eq
      dsimp only at e4
      nlinarith only [e1,e2,e3,e4]
  have p := aux Finset.univ
  have q := congrArg (fun t => t * T) (together r).balance
  change (card (∀ i, W i) * card (∀ i, Fin (r i).copies) + (together r).loss) * T =
      card (∀ i, A i) * T at q
  simp only [a,b,card_pi,card_fin,Finset.prod_mul_distrib,Finset.card_univ] at p q
  rw [card_pi]
  linarith

end Rectangle

abbrev Inputs (D : ι → ℕ) (n : ℕ) := ∀ i, Source (D i) n
abbrev Words (D : ι → ℕ) (n : ℕ) := ∀ i, Word (D i) n
def lengthBits (D : ι → ℕ) (n : ℕ) := ∑ i, bits (D i) n

def block {D : ι → ℕ} (pos : ∀ i, 0 < D i) (n : ℕ) :
    Rectangle (Inputs D n) (Words D n) :=
  Rectangle.together (fun i => code (pos i) n)

theorem sizeBits (D : ι → ℕ) (n : ℕ) :
    card (Inputs D n) = 2 ^ lengthBits D n := by
  simp only [Inputs,Source,card_pi,card_fin,lengthBits,Finset.prod_pow_eq_pow_sum]

theorem blockLoss {D : ι → ℕ} (pos : ∀ i, 0 < D i) (n : ℕ) :
    (block pos n).loss * 2 ^ slack n ≤ card ι * card (Inputs D n) := by
  simpa only [one_mul] using Rectangle.boundTogether (fun i => code (pos i) n)
    (2 ^ slack n) 1 (fun i => by simpa only [one_mul] using (lossBound (pos i) n).le)

/-- The per-block overhead is controlled uniformly in the alphabet sizes. -/
theorem blockBits {D : ι → ℕ} (pos : ∀ i, 0 < D i) (n : ℕ) :
    let extra := (lengthBits D n : ℝ) - logb 2 (card (Words D n))
    0 ≤ extra ∧ extra ≤ card ι * (√(n:ℝ) + 2) := by
  have prob (i : ι) : ((D i:ℝ)^n) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (pos i).ne')
  have eq : logb 2 (card (Words D n)) = ∑ i, (n:ℝ) * logb 2 (D i) := by
    simp only [Words,Word,card_pi,card_fin,Finset.prod_const,Finset.card_univ]
    push_cast
    rw [Real.logb_prod _ _ (fun i _ => prob i)]
    simp only [Real.logb_pow]
  dsimp only
  rw [eq,lengthBits,Nat.cast_sum,← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun i _ => (sqrt_nonneg _).trans (overhead (pos i) n).1
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (overhead (pos i) n).2.le)
    simpa [mul_add] using h

/-- Any two code blocks of equal visible cardinality can be padded
for arbitrary renamings. Only O(sqrt n) bits are needed. -/
theorem blockPadding {D : ι → ℕ} {E : κ → ℕ}
    (p : ∀ i, 0 < D i) (q : ∀ i, 0 < E i) (n : ℕ)
    (labels : Words D n ≃ Words E n) :
    ((lengthBits E n - lengthBits D n : ℕ) : ℝ) ≤ card κ * (√(n:ℝ) + 2) := by
  by_cases z : lengthBits D n ≤ lengthBits E n
  · rw [Nat.cast_sub z]
    have h := (blockBits p n).1
    rw [card_congr labels] at h
    linarith [(blockBits q n).2]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge z)]
    simp only [Nat.cast_zero]
    positivity

/-- Independent encoders admit one common permutation for every column.
The two sets of extra bits have the bounds supplied by blockPadding. -/
theorem blockMatch {D : ι → ℕ} {E : κ → ℕ}
    (p : ∀ i, 0 < D i) (q : ∀ i, 0 < E i) (n : ℕ)
    (labels : Words D n ≃ Words E n) :
    let A := Inputs D n × Fin (2 ^ (lengthBits E n - lengthBits D n))
    let B := Inputs E n × Fin (2 ^ (lengthBits D n - lengthBits E n))
    ∃ e : A ≃ B, ∃ G : Finset A,
      (card A - G.card) * 2 ^ slack n ≤ max (card ι) (card κ) * card A ∧
      ∀ a ∈ G, (block q n).read (e a).1 = labels ((block p n).read a.1) := by
  intro A B
  have e : card A = card B := by
    simp only [A,B,card_prod,card_fin,sizeBits,← pow_add]
    congr 1
    omega
  let k := 2 ^ (lengthBits E n - lengthBits D n)
  let l := 2 ^ (lengthBits D n - lengthBits E n)
  let r := (block p n).pad k
  let s := (block q n).pad l
  obtain ⟨f,G,h,g⟩ := r.matchWords s e labels
  refine ⟨f,G,?_,g⟩
  have diff : card A - G.card = max r.loss s.loss := by rw [← h, Nat.add_sub_cancel_left]
  have hr : r.loss * 2 ^ slack n ≤ card ι * card A := by
    change ((block p n).pad k).loss * _ ≤ _ * card (Inputs D n × Fin k)
    rw [Rectangle.loss_pad,card_prod,card_fin,mul_right_comm,← mul_assoc]
    exact Nat.mul_le_mul_right _ (blockLoss p n)
  have hs : s.loss * 2 ^ slack n ≤ card κ * card B := by
    change ((block q n).pad l).loss * _ ≤ _ * card (Inputs E n × Fin l)
    rw [Rectangle.loss_pad,card_prod,card_fin,mul_right_comm,← mul_assoc]
    exact Nat.mul_le_mul_right _ (blockLoss q n)
  rw [diff]
  rw [← e] at hs
  rcases le_total r.loss s.loss with z|z
  · rw [max_eq_right z]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  · rw [max_eq_left z]
    exact hr.trans (Nat.mul_le_mul_right _ (le_max_left _ _))

#print axioms blockLoss
#print axioms blockBits
#print axioms blockPadding
#print axioms blockMatch
end
end Graviterra.Alphabet
