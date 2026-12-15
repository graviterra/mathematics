import TetraStereo.Combinatorics.EmptySimplexSevenEnergy
import TetraStereo.Combinatorics.EmptySimplexRigiditySlack

/-! The three possible multiplicity profiles at the exceptional prime. -/

namespace EmptySimplexRigidity

open EmptySimplexUpper Finset
open scoped Classical

variable {n : ℕ} {G : Fin n → Point 5}
local instance instEmptySimplexFiveBudgetPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem five_other (hn : n = 15) (H : Tall G 6) {d e : Dir 5} (he : e ≠ d) :
    3 ≤ (bundle G d).card + (bundle G e).card := by
  have ht : (∑ k, (3 - ((bundle G k).card : ℤ))) = 3 := by
    rw [sum_sub_distrib, sum_const, direction_count, hn, card_univ, Fintype.card_option,
      ZMod.card, nsmul_eq_mul]
    decide
  have hs : ({e,d} : Finset (Dir 5)) ⊆ univ := subset_univ _
  have hm (k : Dir 5) : (bundle G k).card ≤ 3 :=
    bundle_le (G := G) (show n = 2*6+3 by omega) H k
  have hl := sum_le_sum_of_subset_of_nonneg
    (f := fun k => 3 - ((bundle G k).card : ℤ)) hs
    (fun k _ _ => by
      dsimp only
      have := hm k
      omega)
  rw [sum_insert (by simp [he]), sum_singleton, ht] at hl
  omega

private theorem five_cost (hn : n = 15) (H : Tall G 6) {d : Dir 5}
    (hd : (bundle G d).card ≤ 1) :
    (∑ e, L G e) + (∑ e, U G e) =
      if (bundle G d).card = 0 then 1200 else 0 := by
  have heq (e : Dir 5) (_ : e ∈ univ) :
      cost 5 (bundle G e).card = baseline 5 (bundle G e).card -
        (if e = d then (if (bundle G d).card = 0 then 12 else 0) else 0) := by
    by_cases he : e = d
    · subst e
      rcases show (bundle G d).card = 0 ∨ (bundle G d).card = 1
        by omega with h|h <;> rw [h, if_pos rfl] <;> decide
    have hm := bundle_le (G := G) (show n = 2*6+3 by omega) H e
    have hh := five_other hn H he
    rw [if_neg he, sub_zero]
    exact cost_standard _ (by omega)
  rw [slack_sum hn H, sum_congr rfl heq, sum_sub_distrib, baseline_sum G hn,
    sum_ite_eq', if_pos (mem_univ d)]
  split <;> decide

private theorem five_left_zero (hn : n = 15) (H : Tall G 6)
    (hz : (∑ e, L G e) = 0) (e : Dir 5) :
    L G e = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun k _ => L_nonneg hn H k)).mp hz e (mem_univ e)

private theorem five_pairs (hn : n = 15) (H : Tall G 6) (d : Dir 5)
    (hh : ∀ e, e ≠ d → Opposite G e ∨ 1200 ≤ L G e) :
    6000 ≤ (∑ e, L G e) + 1200 * ((univ.filter (Opposite G)).card : ℤ) := by
  have hl (e : Dir 5) (_ : e ∈ univ) :
      (1200 : ℤ) ≤ L G e + 1200 * (if Opposite G e then 1 else 0) +
       (if e = d then 1200 else 0) := by
    have := L_nonneg hn H e
    by_cases he : e = d
    · rw [if_pos he]
      split <;> omega
    rw [if_neg he]
    split
    · omega
    · next ho =>
      have := (hh e he).resolve_left ho
      omega
  have ht := sum_le_sum hl
  rw [sum_const, card_univ, Fintype.card_option, ZMod.card, nsmul_eq_mul, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq',
    if_pos (mem_univ d)] at ht
  norm_num only at ht
  change 7200 ≤ (∑ e, L G e) + 1200 * ((univ.filter (Opposite G)).card : ℤ) + 1200 at ht
  omega

/-- At five a nonstandard system has one singleton and zero row loss,
or one empty direction with only five triples and a total loss of 1200. -/
theorem five_budget (G : Fin n → Point 5) (hn : n = 15) (H : Tall G 6) :
    Standard G ∨
    (∃ d, (bundle G d).card = 1 ∧ U G d = 0 ∧ 5 ≤ (univ.filter (Opposite G)).card) ∨
    (∃ d, (bundle G d).card = 0 ∧ (∀ e, e ≠ d → (bundle G e).card = 3) ∧
      4 ≤ (univ.filter (Opposite G)).card ∧ U G d ≤ 1200 ∧
      (1200 ≤ U G d → ∀ e, (bundle G e).card = 3 → Opposite G e)) := by
  have hm (e : Dir 5) : (bundle G e).card ≤ 3 :=
    bundle_le (G := G) (show n = 2*6+3 by omega) H e
  by_cases ha : ∃ d, (bundle G d).card ≤ 1
  · right
    obtain ⟨d,hd⟩ := ha
    have hcost := five_cost hn H hd
    have hl : 0 ≤ ∑ e, L G e := sum_nonneg (fun e _ => L_nonneg hn H e)
    have hu : U G d ≤ ∑ e, U G e :=
      single_le_sum (fun e _ => U_nonneg hn H e) (mem_univ d)
    have hu' := U_nonneg hn H d
    by_cases hz : (bundle G d).card = 0
    · right
      rw [if_pos hz] at hcost
      have h₃ (e : Dir 5) (he : e ≠ d) : (bundle G e).card = 3 := by
        have := five_other hn H he
        have := hm e
        omega
      have hp := five_pairs hn H d (fun e he => or_iff_not_imp_left.mpr
        (fun ho => no_opp_five G (nonzero hn H) e (h₃ e he) ho))
      refine ⟨d, hz, h₃, by omega, by omega, ?_⟩
      intro h e he
      exact L_zero_pair hn H (Or.inr he) (five_left_zero hn H (by omega) e)
    · left
      rw [if_neg hz] at hcost
      have hp := five_pairs hn H d (by
        intro e he
        have := five_other hn H he
        have := hm e
        exact Or.inl (L_zero_pair hn H (by omega) (five_left_zero hn H (by omega) e)))
      exact ⟨d, by omega, by omega, by omega⟩
  · left
    apply standard_of_counts hn H
    intro d
    have := hm d
    have : ¬ (bundle G d).card ≤ 1 := fun hh => ha ⟨d,hh⟩
    omega

assert_kernel_only five_budget

end EmptySimplexRigidity
