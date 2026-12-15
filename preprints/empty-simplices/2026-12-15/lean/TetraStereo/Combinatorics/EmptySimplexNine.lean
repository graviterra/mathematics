import TetraStereo.Combinatorics.EmptySimplexLimit

/-! # A nine-point ternary cap gives a strict improvement over binary blocks. -/
namespace EmptySimplex

private abbrev TernaryPair := ZMod 3 × ZMod 3

private def liftNine (v : TernaryPair) (i : Fin 3) : ZMod 3 :=
  if i = 0 then v.1 else if i = 1 then v.2 else v.1^2 + v.2^2

private theorem square_sum :
    ∀ x y z : ZMod 3, x+y+z = 0 → x^2+y^2+z^2 = -(x-y)^2 := by decide +kernel

private theorem anisotropic :
    ∀ x y : ZMod 3, x^2+y^2 = 0 → x = 0 ∧ y = 0 := by decide +kernel

private theorem nine_zero {u v w : TernaryPair}
    (h : liftNine u + liftNine v + liftNine w = 0) : u = v := by
  have hx : u.1 + v.1 + w.1 = 0 := by simpa [liftNine] using congrFun h 0
  have hy : u.2 + v.2 + w.2 = 0 := by simpa [liftNine] using congrFun h 1
  have hz : u.1^2+v.1^2+w.1^2 + (u.2^2+v.2^2+w.2^2) = 0 := by
    simpa [liftNine, add_assoc, add_comm, add_left_comm] using congrFun h 2
  rw [square_sum _ _ _ hx, square_sum _ _ _ hy, ← neg_add, neg_eq_zero] at hz
  obtain ⟨h₁,h₂⟩ := anisotropic _ _ hz
  exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)

/-- The graph of the anisotropic quadratic form x² + y² over the field of three elements. -/
theorem block_nine : Block 9 3 := by
  have hc : Fintype.card (Fin 9) ≤ Fintype.card TernaryPair := by
    simp [TernaryPair, Fintype.card_prod, ZMod.card]
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨3, Nat.prime_three, fun i ↦ liftNine (v i), ?_⟩
  intro a ha i j
  rw [Fin.sum_univ_three] at ha
  have h₁ := v.injective (nine_zero ha)
  rw [add_right_comm] at ha
  have h₂ := v.injective (nine_zero ha)
  fin_cases i <;> fin_cases j <;> simp [← h₁, ← h₂]

/-- As 8 < 9, the ternary block costs strictly less per logarithmic unit
than the binary construction in the leading-coefficient limit. -/
theorem strict_upper : coefficient ≤ 3 / Real.log 9 ∧ 3 / Real.log 9 < 1 / Real.log 2 := by
  constructor
  · exact csInf_le ⟨_,lower_cost⟩ ⟨9,3,by decide,block_nine,by norm_num⟩
  · apply (div_lt_div_iff₀ (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))).mpr
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2^3) (by norm_num : (2 : ℝ)^3 < 9)
    rw [Real.log_pow] at h
    norm_num at h ⊢
    exact h

assert_kernel_only block_nine
assert_kernel_only strict_upper
end EmptySimplex
