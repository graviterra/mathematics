import TetraStereo.Combinatorics.EmptySimplexSevenEnergy
import TetraStereo.Combinatorics.EmptySimplexRigiditySlack

/-! Finite slack estimates at seven. -/

namespace EmptySimplexRigidity

open EmptySimplexUpper Finset

variable {n : ℕ} {G : Fin n → Point 7}
local instance instEmptySimplexSevenBudgetPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem seven_full (hn : n = 19) (H : Tall G 8)
    (he : ∀ d, (bundle G d).card ≠ 0) : Standard G := by
  have hc d (_ : d ∈ univ) : baseline 7 (bundle G d).card ≤ cost 7 (bundle G d).card := by
    have hm := bundle_le (G := G) (show n = 2*8+3 by omega) H d
    have h := he d
    rcases show (bundle G d).card = 1 ∨ (bundle G d).card = 2 ∨ (bundle G d).card = 3
      by omega with hm|hm|hm <;> rw [hm] <;> decide
  have heq := le_antisymm (sum_le_sum hc)
    ((second_moment G (by omega) H (nonzero hn H)).trans_eq (baseline_sum G hn).symm)
  apply standard_of_counts hn H
  intro d
  have hh := (sum_eq_sum_iff_of_le hc).mp heq d (mem_univ d)
  have hm := bundle_le (G := G) (show n = 2*8+3 by omega) H d
  have h := he d
  by_cases h₁ : (bundle G d).card = 1
  · rw [h₁] at hh
    exact (show baseline 7 1 ≠ cost 7 1 by decide) hh |>.elim
  omega

private theorem deficit_seven (hn : n = 19) :
    (∑ d, (3 - ((bundle G d).card : ℤ))) = 5 := by
  rw [sum_sub_distrib, sum_const, direction_count, hn, card_univ, Fintype.card_option,
    ZMod.card, nsmul_eq_mul]
  decide

private theorem seven_one_empty (hn : n = 19) (H : Tall G 8)
    {e : Dir 7} (he : (bundle G e).card = 0) (d : Dir 7)
    (hd : (bundle G d).card = 0) : d = e := by
  by_contra hne
  have h (k : Dir 7) (_ : k ∈ univ) :
      (if k = d then (3 : ℤ) else 0) + (if k = e then (3 : ℤ) else 0)
        ≤ 3 - ((bundle G k).card : ℤ) := by
    have := bundle_le (G := G) (show n = 2*8+3 by omega) H k
    by_cases hkd : k = d
    · simp [hkd, hne, hd]
    by_cases hke : k = e
    · simp [hke, Ne.symm hne, he]
    simp only [if_neg hkd, if_neg hke]
    omega
  have hh := sum_le_sum h
  rw [sum_add_distrib, deficit_seven hn] at hh
  simp at hh

/-- With an empty direction the entire row budget is at most 2352.
Losing a second opposite pair requires at least half this budget. -/
theorem seven_budget [DecidablePred (Opposite G)] (hn : n = 19) (H : Tall G 8)
    {e : Dir 7} (he : (bundle G e).card = 0) :
    U G e ≤ 2352 ∧
    U G e + 2352 * (8 - ((univ.filter (Opposite G)).card : ℤ)) ≤ 5880 := by
  have hl d : 0 ≤ L G d := L_nonneg hn H d
  have ht := slack_sum hn H
  norm_num only at ht
  have hu : U G e ≤ ∑ d, U G d :=
    single_le_sum (fun d _ => U_nonneg hn H d) (mem_univ e)
  have hb := baseline_sum G hn
  have hc (d : Dir 7) (_ : d ∈ univ) :
      baseline 7 (bundle G d).card - (if d = e then 8 else 0) ≤ cost 7 (bundle G d).card := by
    have hm := bundle_le (G := G) (show n = 2*8+3 by omega) H d
    by_cases h : d = e
    · rw [h, he, if_pos rfl]
      decide
    have hz := mt (seven_one_empty hn H he d) h
    rw [if_neg h]
    rcases show (bundle G d).card = 1 ∨ (bundle G d).card = 2 ∨ (bundle G d).card = 3
      by omega with hm|hm|hm <;> rw [hm] <;> decide
  have h₁ := sum_le_sum hc
  rw [sum_sub_distrib, hb, sum_ite_eq', if_pos (mem_univ e)] at h₁
  have h₂ (d : Dir 7) (_ : d ∈ univ) :
      2352 * (1 - (if Opposite G d then (1:ℤ) else 0)) ≤
        L G d + 294 * (cost 7 (bundle G d).card - baseline 7 (bundle G d).card) +
          588 * (3 - ((bundle G d).card : ℤ)) + (if d = e then 2940 else 0) := by
    have hm := bundle_le (G := G) (show n = 2*8+3 by omega) H d
    have hh := hl d
    by_cases h : d = e
    · rw [h, he, if_pos rfl]
      have := hl e
      norm_num [cost, baseline, oddWeight]
      split <;> omega
    have hz := mt (seven_one_empty hn H he d) h
    rw [if_neg h]
    by_cases hm' : (bundle G d).card = 1
    · rw [hm']
      norm_num [cost, baseline, oddWeight]
      split <;> omega
    have h23 : (bundle G d).card = 2 ∨ (bundle G d).card = 3 := by omega
    rw [cost_standard _ h23]
    split
    · omega
    · next ho =>
      have hs : 2352 ≤ L G d := no_opp_seven G (nonzero hn H) d h23 ho
      omega
  have h₃ := sum_le_sum h₂
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_option, ZMod.card,
    nsmul_eq_mul, mul_one, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, hb,
    ← mul_sum, deficit_seven hn, sum_ite_eq', if_pos (mem_univ e)] at h₃
  have h₄ := sum_nonneg (s := univ) (fun d _ => hl d)
  norm_num only at h₃
  constructor <;> linarith

end EmptySimplexRigidity
