import TetraStereo.Combinatorics.EmptySimplexNumeratorRows

/-!
# The full prime-five numerator dichotomy

The count over the twenty-five messages is forced by the shape, independently
of the order and scales of the opposite pairs. On the exceptional line the
four nonzero multiples of a normal give heights six through nine once each.
-/
namespace EmptySimplexFive
open EmptySimplexUpper EmptySimplexRigidity Finset
local instance instEmptySimplexNumeratorPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem standard_distribution {G : Matrix} (H : Tall G 6) (h : Standard G) :
    ∀ j, coefficient G j = regularCount j := by
  intro j
  have hc := h.2.2.1
  have hs :
      (∑ d, rowCount G d j) =
        (∑ _d ∈ triples G, if j = 6 then 4 else 0) +
        ∑ _d ∈ univ \ triples G, if j = 6 ∨ j = 7 then 2 else 0 := by
    rw [← sum_sdiff (subset_univ (triples G)), add_comm]
    refine congrArg₂ Nat.add ?_ ?_
    · apply sum_congr rfl
      intro d hd
      exact three_count H (mem_filter.mp hd).2 j
    · apply sum_congr rfl
      intro d hd
      have hn : (bundle G d).card ≠ 3 :=
        fun he ↦ (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
      exact two_count H ((h.2.1 d).1.resolve_right hn) j
  rw [split_count, hs, sum_const, sum_const, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_option, ZMod.card, hc, smul_eq_mul, smul_eq_mul]
  unfold regularCount
  split_ifs <;> omega

private theorem scale_histogram {b : ZMod 5} (hb : b ≠ 0) (j : ℕ) :
    (∑ a ∈ univ.erase 0, if 5 + (b*a).val = j then 1 else 0) =
      if 6 ≤ j ∧ j ≤ 9 then 1 else 0 := by
  by_cases hj : j < 10
  · have check : ∀ t : ZMod 5, t ≠ 0 → ∀ i : Fin 10,
        (∑ a ∈ univ.erase 0, if 5 + (t*a).val = i.val then 1 else 0) =
          if 6 ≤ i.val ∧ i.val ≤ 9 then 1 else 0 := by decide +kernel
    exact check b hb ⟨j,hj⟩
  · rw [if_neg (show ¬(6 ≤ j ∧ j ≤ 9) by omega)]
    apply sum_eq_zero
    intro a _
    have := ZMod.val_lt (b*a)
    exact if_neg (by omega)

private theorem line_distribution {G : Matrix} (hg : ∀ i, G i ≠ 0)
    {d : Dir 5} (hd : (bundle G d).card = 0)
    (hm : ∀ e, e ≠ d → (bundle G e).card = 3 ∧ Opposite G e)
    {b : ZMod 5} (hb : b ≠ 0)
    (he : (triples G).image (residual G) = univ.filter (fun v ↦ coord d v = b))
    (j : ℕ) : rowCount G d j = if 6 ≤ j ∧ j ≤ 9 then 1 else 0 := by
  have hm' (e : Dir 5) : (bundle G e).card = 0 ∨ (bundle G e).card = 2 ∨
      (bundle G e).card = 3 := by
    by_cases h : e = d
    · exact Or.inl (h.symm ▸ hd)
    · exact Or.inr (Or.inr (hm e h).1)
  have hp' (e : Dir 5) (ht : (bundle G e).card = 2 ∨ (bundle G e).card = 3) :
      Opposite G e := (hm e (by rintro rfl; omega)).2
  have hc : (triples G).card = 5 := by
    have hl := card_pos.mpr (show (emptyDirs G).Nonempty from ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩⟩)
    have := triple_count rfl hm'
    omega
  have hw (a : ZMod 5) (ha : a ≠ 0) : rowWeight G d a = 5*(5+(b*a).val) := by
    have hp := weight_pair hg d ha
    have hs : balance G (row d a) = 5 * swing (b*a) := by
      rw [balance_triples hm' hp']
      calc
        _ = ∑ _i ∈ triples G, swing (b*a) := by
          apply sum_congr rfl
          intro i hi
          have hi' := mem_image_of_mem (residual G) hi
          rw [he] at hi'
          simp only [(mem_filter.mp hi').2]
        _ = _ := by rw [sum_const, hc, nsmul_eq_mul]; norm_num
    rw [← weight_balance, swing_val _ (mul_ne_zero hb ha)] at hs
    omega
  rw [← scale_histogram hb]
  apply sum_congr rfl
  intro a ha
  rw [hw a (mem_erase.mp ha).1]
  split_ifs <;> omega

theorem exceptional_distribution {G : Matrix} (H : Tall G 6) (h : Exceptional G) :
    ∀ j, coefficient G j = exceptionalCount j := by
  intro j
  obtain ⟨hg,d,hd,hm,b,hb,he⟩ := h
  have hs : (∑ e ∈ univ.erase d, rowCount G e j) = 5 * (if j = 6 then 4 else 0) := by
    calc
      _ = ∑ _e ∈ univ.erase d, if j = 6 then 4 else 0 := by
        apply sum_congr rfl
        intro e he'
        exact three_count H (hm e (mem_erase.mp he').1).1 j
      _ = _ := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option,
          ZMod.card, smul_eq_mul]
  rw [split_count, ← add_sum_erase _ (fun e ↦ rowCount G e j) (mem_univ d), hs,
    line_distribution hg hd hm hb he]
  unfold exceptionalCount
  split_ifs <;> omega

/-- A single choice of numerator determines all exponents simultaneously. -/
theorem numerator_dichotomy (G : Matrix) (H : Tall G 6) (shape : Standard G ∨ Exceptional G) :
    (∀ j, coefficient G j = regularCount j) ∨ (∀ j, coefficient G j = exceptionalCount j) :=
  shape.imp (standard_distribution H) (exceptional_distribution H)

assert_kernel_only standard_distribution
assert_kernel_only exceptional_distribution
assert_kernel_only numerator_dichotomy
end EmptySimplexFive
