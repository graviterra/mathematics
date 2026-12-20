import TetraStereo.Combinatorics.AlphabetDetail

/-! Lift the exceptional count estimate to a uniform bound on the
variation of information at every level, including early hidden bits. -/
namespace Graviterra.Alphabet
open Fintype Real
noncomputable section
variable {A B C X W U ι J K : Type} [Fintype A]

theorem intersectLoss [DecidableEq A] (S T : Finset A) {p q d : ℕ}
    (s : (card A - S.card) * d ≤ p * card A)
    (t : (card A - T.card) * d ≤ q * card A) :
    (card A - (S ∩ T).card) * d ≤ (p + q) * card A := by
  have h := Finset.card_union_add_card_inter S T
  have g := Finset.card_le_univ (S ∪ T)
  have k : card A - (S ∩ T).card ≤ (card A - S.card) + (card A - T.card) := by omega
  refine (Nat.mul_le_mul_right d k).trans ?_
  rw [add_mul,add_mul]
  exact Nat.add_le_add s t

/-- A retained block can be any independent factor in the whole diagram.
The complement has no effect on the exceptional fraction. -/
theorem pullCore [Fintype B] [Fintype W] [Fintype J]
    (r : Rectangle B W) (split : A ≃ B × J) {p d : ℕ}
    (hr : r.loss * d ≤ p * card B) :
    ∃ S : Finset A, (card A - S.card) * d ≤ p * card A ∧
      ∀ a ∈ S, (split a).1 ∈ r.good := by
  refine ⟨(r.good ×ˢ Finset.univ).map split.symm.toEmbedding,?_,?_⟩
  · rw [Finset.card_map,Finset.card_product,Finset.card_univ,card_congr split,card_prod,
      Rectangle.card_good,← Nat.sub_mul,mul_right_comm,← mul_assoc]
    exact Nat.mul_le_mul_right _ hr
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using
      (show (split (split.symm b)).1 ∈ r.good from by
        rw [Equiv.apply_symm_apply]; exact (Finset.mem_product.mp hb).1)

theorem sqrt_slack (n : ℕ) : √(n:ℝ) ≤ (2:ℝ) ^ slack n := by
  refine (Nat.le_ceil _).trans ?_
  change (slack n:ℝ) ≤ _
  exact_mod_cast (Nat.lt_two_pow_self (n := slack n)).le

theorem exceptionCost [Nonempty A] (S : Finset A) {n p : ℕ} {M : ℝ}
    (h : (card A - S.card) * 2 ^ slack n ≤ p * card A)
    (size : 1 + log (card A) ≤ M * n) :
    delta S * (1 + log (card A)) ≤ p * M * √(n:ℝ) := by
  have nA : (0:ℝ) < card A := by exact_mod_cast Fintype.card_pos (α := A)
  have dh : 0 ≤ delta S :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast Finset.card_le_univ S)) nA.le
  have bound : delta S * √(n:ℝ) ≤ p := by
    refine (mul_le_mul_of_nonneg_left (sqrt_slack n) dh).trans ?_
    rw [delta,div_mul_eq_mul_div,div_le_iff₀ nA,← Nat.cast_sub (Finset.card_le_univ S)]
    exact_mod_cast h
  by_cases m : 0 ≤ M
  · refine (mul_le_mul_of_nonneg_left size dh).trans ?_
    calc
      _ = delta S * √(n:ℝ) * (M * √(n:ℝ)) := by
        calc
          _ = delta S * (M * √(n:ℝ)^2) := by rw [sq_sqrt (Nat.cast_nonneg n)]
          _ = _ := by ring
      _ ≤ p * (M * √(n:ℝ)) := mul_le_mul_of_nonneg_right bound (mul_nonneg m (sqrt_nonneg _))
      _ = _ := by ring
  · linarith [Real.log_natCast_nonneg (card A),
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge m) (Nat.cast_nonneg (α := ℝ) n)]

/-- An explicit linear bound on the log of the coded carrier. -/
theorem blockSize [Fintype ι] [DecidableEq ι] {D : ι → ℕ} (pos : ∀ i, 0 < D i)
    {n : ℕ} (hn : 1 ≤ n) :
    1 + log (card (Inputs D n)) ≤
      (1 + (∑ i, (logb 2 (D i) + 3)) * log 2) * n := by
  have b : (1:ℝ) ≤ n := by exact_mod_cast hn
  have sq : √(n:ℝ) ≤ n :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have bitsLe : (lengthBits D n : ℝ) ≤ (∑ i, (logb 2 (D i) + 3)) * n := by
    rw [lengthBits,Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by nlinarith [(overhead (pos i) n).2]
  rw [sizeBits,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  nlinarith only [b,mul_le_mul_of_nonneg_right bitsLe (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

/-- The matching set need only guarantee equality of visible readings.
Two independent projections supply the needed early hidden cores. -/
theorem levelBound [Nonempty A] [Fintype B] [Fintype C] [Fintype W] [Fintype U]
    [Fintype J] [Fintype K] (r : Rectangle B W) (s : Rectangle C U)
    (hr : 0 < r.copies) (hs : 0 < s.copies) (b : A ≃ B × J) (c : A ≃ C × K)
    (l m t : ℝ) (v w : A → X) (G : Finset A) (agree : ∀ a ∈ G, v a = w a)
    (left : t ≤ min l 0 → ∃ recover : X → W, ∀ a, recover (v a) = r.read (b a).1)
    (right : t ≤ min m 0 → ∃ recover : X → U, ∀ a, recover (w a) = s.read (c a).1)
    {n p q u : ℕ} {M L : ℝ}
    (ok : (card A - G.card) * 2 ^ slack n ≤ u * card A)
    (pr : r.loss * 2 ^ slack n ≤ p * card B)
    (ps : s.loss * 2 ^ slack n ≤ q * card C)
    (size : 1 + log (card A) ≤ M * n)
    (hidden : log r.copies + log s.copies ≤ L * √(n:ℝ)) :
    variation (timed v (fun a => (b a).1) l t) (timed w (fun a => (c a).1) m t) ≤
      ((L + 2 * (↑(u + (p + q)) : ℝ) * M) / log 2) * √(n:ℝ) := by
  classical
  obtain ⟨P,hp,ep⟩ := pullCore r b pr
  obtain ⟨Q,hq,eq⟩ := pullCore s c ps
  let S := G ∩ (P ∩ Q)
  have h := exceptionCost S (intersectLoss _ _ ok (intersectLoss _ _ hp hq)) size
  have z := timedVariation r s hr hs (fun a => (b a).1) (fun a => (c a).1) l m t v w S
    (fun a ha => agree a (Finset.mem_inter.mp ha).1)
    (fun e => by
      obtain ⟨f,hf⟩ := left e
      exact ⟨f,fun a ha => ⟨ep a (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).1,hf a⟩⟩)
    (fun e => by
      obtain ⟨f,hf⟩ := right e
      exact ⟨f,fun a ha => ⟨eq a (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).2,hf a⟩⟩)
  refine z.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith only [hidden,h]) (Real.log_nonneg (by norm_num))

#print axioms pullCore
#print axioms exceptionCost
#print axioms blockSize
#print axioms levelBound
end
end Graviterra.Alphabet
