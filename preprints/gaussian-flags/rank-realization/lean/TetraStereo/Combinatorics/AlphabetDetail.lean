import TetraStereo.Combinatorics.AlphabetEntropy

/-! Hidden copies are retained through the first loss or zero, whichever
comes first. The early partition may be negative-time. The proof charges
for a copy index only while the visible observation recovers its word. -/
namespace Graviterra.Alphabet
open Fintype Real
noncomputable section
variable {ι A B C W U X : Type}

theorem codePos {D : ℕ} (pos : 0 < D) (n : ℕ) :
    0 < (code pos n).copies := by
  change 0 < card (Source D n) / card (Word D n)
  have h : D^n ≤ 2^bits D n :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ slack n)).trans (capacity pos n)
  apply Nat.div_pos
  · simpa [Source,Word] using h
  · simp [Word]; exact pow_pos pos n

theorem blockPos [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    (pos : ∀ i, 0 < D i) (n : ℕ) : 0 < (block pos n).copies := by
  change 0 < card (∀ i, Fin (code (pos i) n).copies)
  exact Fintype.card_pos_iff.mpr ⟨fun i => ⟨0,codePos (pos i) n⟩⟩

theorem logCopies [Fintype B] [Fintype W] (r : Rectangle B W)
    (hc : 0 < r.copies) (hw : 0 < card W) :
    log r.copies ≤ log (card B) - log (card W) := by
  have h : ((card W:ℝ) * r.copies) ≤ card B := by
    exact_mod_cast (show card W * r.copies ≤ card B by
      have p := r.balance
      omega)
  have w : 0 < (card W:ℝ) := by exact_mod_cast hw
  have c : 0 < (r.copies:ℝ) := by exact_mod_cast hc
  have g := log_le_log (mul_pos w c) h
  rw [log_mul w.ne' c.ne'] at g
  linarith

theorem blockCopies [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    (pos : ∀ i, 0 < D i) (n : ℕ) :
    log (block pos n).copies ≤ card ι * (√(n:ℝ) + 2) * log 2 := by
  have z : 0 < card (Words D n) :=
    Fintype.card_pos_iff.mpr ⟨fun i _ => ⟨0,pos i⟩⟩
  refine (logCopies _ (blockPos pos n) z).trans ?_
  have u := mul_le_mul_of_nonneg_right (blockBits pos n).2
    (show (0:ℝ) ≤ log 2 by exact log_nonneg (by norm_num))
  rw [sizeBits,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [sub_mul,Real.logb,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'] at u
  exact u

/-- Padding by k bits costs exactly k log 2 in the log of the copy count. -/
theorem padCopies (r : Rectangle B W) (hc : 0 < r.copies) (k : ℕ) :
    log (r.pad (2^k)).copies = log r.copies + k * log 2 := by
  change log ((r.copies * 2^k : ℕ) : ℝ) = _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),log_pow]

/-- The retained block B may itself be a product, with its own local
code. A spectator is dropped at zero by setting first = 0. -/
def timed (v : A → X) (src : A → B) (first t : ℝ) (a : A) : X × Option B :=
  (v a, if t ≤ min first 0 then some (src a) else none)

theorem timed_after (v : A → X) (src : A → B) {first t : ℝ}
    (h : min first 0 < t) (a : A) :
    timed v src first t a = (v a,none) := by simp [timed,not_le.mpr h]

theorem timed_spectator (v : A → X) (src : A → B) {t : ℝ}
    (h : t ≤ 0) (a : A) :
    timed v src 0 t a = (v a,some (src a)) := by simp [timed,h]

variable [Fintype A] [Nonempty A]

/-- Early hidden detail is decoded from the whole visible word and the
copy index. After the drop even the index is unnecessary. -/
theorem timedBound [Fintype W] {Y : Type} (r : Rectangle B W) (hc : 0 < r.copies)
    (src : A → B) (first t : ℝ) (v : A → X) (g : A → Y)
    (S : Finset A) (predict : Y → X) (agree : ∀ a ∈ S, predict (g a) = v a)
    (early : t ≤ min first 0 → ∃ recover : X → W,
      ∀ a ∈ S, src a ∈ r.good ∧ recover (v a) = r.read (src a)) :
    conditional (timed v src first t) g ≤
      (if t ≤ min first 0 then log r.copies else 0) + delta S * (1 + log (card A)) := by
  by_cases h : t ≤ min first 0
  · obtain ⟨recover,H⟩ := early h
    haveI : Nonempty (Fin r.copies) := ⟨⟨0,hc⟩⟩
    let dec := fun (y : Y) (j : Fin r.copies) =>
      (predict y,some (r.place (recover (predict y),j)))
    rw [if_pos h,← card_fin r.copies]
    apply decodeBound _ _ _ dec
    intro a ha
    obtain ⟨hin,he⟩ := H a ha
    obtain ⟨⟨w,j⟩,_,eq⟩ := Finset.mem_map.mp hin
    refine ⟨j,?_⟩
    simp only [timed,h,if_true,dec,agree a ha,he,← eq,r.decode]
  · rw [if_neg h]
    have p := decodeBound (timed v src first t) g S
      (fun y (_ : Unit) => (predict y,none))
      (fun a ha => ⟨(),by simp [timed,h,agree a ha]⟩)
    simpa using p

/-- Visible matching plus both hidden costs. Each side may have a
different first loss time and a different retained block. -/
theorem timedVariation [Fintype W] [Fintype U]
    (r : Rectangle B W) (s : Rectangle C U) (hr : 0 < r.copies) (hs : 0 < s.copies)
    (b : A → B) (c : A → C) (l m t : ℝ) (v w : A → X) (S : Finset A)
    (agree : ∀ a ∈ S, v a = w a)
    (left : t ≤ min l 0 → ∃ recover : X → W,
      ∀ a ∈ S, b a ∈ r.good ∧ recover (v a) = r.read (b a))
    (right : t ≤ min m 0 → ∃ recover : X → U,
      ∀ a ∈ S, c a ∈ s.good ∧ recover (w a) = s.read (c a)) :
    variation (timed v b l t) (timed w c m t) ≤
      (log r.copies + log s.copies + 2 * delta S * (1 + log (card A))) / log 2 := by
  have h := timedBound r hr b l t v (timed w c m t) S Prod.fst
    (fun a ha => (agree a ha).symm) left
  have k := timedBound s hs c m t w (timed v b l t) S Prod.fst
    (fun a ha => agree a ha) right
  have p : (if t ≤ min l 0 then log r.copies else 0) ≤ log r.copies := by
    split <;> simp [Real.log_natCast_nonneg]
  have q : (if t ≤ min m 0 then log s.copies else 0) ≤ log s.copies := by
    split <;> simp [Real.log_natCast_nonneg]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))

#print axioms blockCopies
#print axioms padCopies
#print axioms timedBound
#print axioms timedVariation
end
end Graviterra.Alphabet
