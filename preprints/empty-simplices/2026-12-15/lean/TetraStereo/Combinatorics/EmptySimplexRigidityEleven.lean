import TetraStereo.Combinatorics.EmptySimplexRigidityTriples

/-! The sharp odd rank-two bound has no exceptional configuration at eleven. -/
namespace EmptySimplexRigidity
open EmptySimplexUpper Finset
local instance instEmptySimplexRigidityElevenPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {n : ℕ}

private theorem no_singleton {G : Fin n → Point 11} (hn : n = 27) (H : Tall G 12)
    (d : Dir 11) : (bundle G d).card = 0 ∨ (bundle G d).card = 2 ∨ (bundle G d).card = 3 := by
  have h := large_cost hn H (by decide) d
  have hle := bundle_le (G := G) (show n = 2*12+3 from hn) H d
  by_contra! hb
  have hm : (bundle G d).card = 1 := by omega
  norm_num [hm, cost, oddWeight, baseline] at h

private theorem zero_losses {G : Fin n → Point 11} (hn : n = 27) (H : Tall G 12) :
    (∀ d, L G d = 0) ∧ (∀ d, U G d = 0) := by
  have hc : (∑ d, cost 11 (bundle G d).card) = 0 :=
    (sum_congr rfl fun d _ ↦ large_cost hn H (by decide) d).trans (baseline_sum G hn)
  have h := slack_sum hn H
  rw [hc, mul_zero] at h
  have hl (d) (_ : d ∈ univ) := L_nonneg hn H d
  have hu (d) (_ : d ∈ univ) := U_nonneg hn H d
  have hl' := sum_nonneg hl
  have hu' := sum_nonneg hu
  exact ⟨fun d ↦ (sum_eq_zero_iff_of_nonneg hl).mp (by omega) d (mem_univ d),
    fun d ↦ (sum_eq_zero_iff_of_nonneg hu).mp (by omega) d (mem_univ d)⟩

private theorem nine_if_empty {G : Fin n → Point 11} (hn : n = 27) (H : Tall G 12)
    {d : Dir 11} (hd : d ∈ emptyDirs G) :
    (triples G).card = 9 ∧ many (triples G) (fun i ↦ coord d (residual G i)) := by
  have he := (mem_filter.mp hd).2
  obtain ⟨hl, hu⟩ := zero_losses hn H
  have hp e hm := L_zero_pair hn H hm (hl e)
  have hem := no_singleton hn H
  obtain ⟨hc,hc'⟩ := triple_count hn hem
  apply sharp_projections (Or.inr (Or.inr rfl)) (by omega) (by omega)
  · intro i hi
    obtain ⟨j,hj,hj'⟩ := residual_three (hp i (Or.inr (mem_filter.mp hi).2)) (mem_filter.mp hi).2
    rw [hj']
    exact coord_nonzero_of_empty (nonzero hn H) he j
  · intro a ha
    have hz := U_zero_gap hn H (hu d) ha
    unfold gap at hz
    rw [balance_triples hem hp, he] at hz
    norm_num at hz ⊢
    omega

/-- A three-by-three obstruction rules out every empty direction at eleven. -/
theorem eleven_rigidity (G : Fin n → Point 11) (hn : n = 27) (H : Tall G 12) :
    Standard G := by
  have hm := no_singleton hn H
  apply standard_of_counts hn H
  intro d
  refine (hm d).resolve_left ?_
  intro hd
  have hd' : d ∈ emptyDirs G := mem_filter.mpr ⟨mem_univ d,hd⟩
  have ht := (nine_if_empty hn H hd').1
  have hc := (triple_count hn hm).1
  obtain ⟨u,v,w,huv,huw,hvw,he⟩ := card_eq_three.mp
    (show (emptyDirs G).card = 3 by omega)
  have hp e h3 := L_zero_pair hn H (Or.inr h3) ((zero_losses hn H).1 e)
  have many_at (q : Dir 11) (hq : q ∈ emptyDirs G) := (nine_if_empty hn H hq).2
  exact no_grid (by decide) ht (residual_inj (nonzero hn H) hp) huv huw hvw
    (many_at u (by simp [he])) (many_at v (by simp [he])) (many_at w (by simp [he]))

assert_kernel_only eleven_rigidity
end EmptySimplexRigidity
