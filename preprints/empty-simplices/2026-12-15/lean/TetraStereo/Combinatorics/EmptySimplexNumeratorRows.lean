import TetraStereo.Combinatorics.EmptySimplexFiveLine
import TetraStereo.Combinatorics.EmptySimplexLowerFive

/-! # Count the twenty-five messages direction by direction -/
namespace EmptySimplexFive
open EmptySimplexUpper EmptySimplexRigidity Finset
local instance instEmptySimplexNumeratorRowsPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem partition (f : Point 5 → ℕ) :
    (∑ r, f r) = f 0 + ∑ d, ∑ a ∈ univ.erase 0, f (row d a) := by
  choose k hk using (exists_killed (p := 5))
  rw [← add_sum_erase _ f (mem_univ 0), ← sum_fiberwise _ k]
  congr 1
  symm
  apply sum_congr rfl
  intro d _
  apply sum_bij (fun a _ ↦ row d a)
  · intro a ha
    have hr := row_ne d (mem_erase.mp ha).1
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hr, mem_univ _⟩,
      unique_annihilator hr (hk _) (row_ann d a)⟩
  · intro a _ b _ heq
    cases d <;> simp [row, normal] at heq <;> tauto
  · intro r hr
    obtain ⟨h, hkr⟩ := mem_filter.mp hr
    have hr0 := (mem_erase.mp h).1
    have hd : project d r = 0 := hkr ▸ hk r
    obtain ⟨a, ha⟩ : ∃ a, row d a = r := by
      cases d with
      | none =>
        refine ⟨r.1, Prod.ext ?_ ?_⟩
        · simp [row, normal]
        · simpa [row, normal] using hd.symm
      | some t =>
        refine ⟨r.2, Prod.ext ?_ ?_⟩
        · simp only [project] at hd
          rw [add_eq_zero_iff_eq_neg] at hd
          simp [row, normal, hd, mul_comm]
        · simp [row, normal]
    exact ⟨a, mem_erase.mpr ⟨fun h0 ↦ hr0 (by rw [← ha, h0]; simp [row]), mem_univ _⟩, ha⟩
  · intro _ _
    rfl


/-- The unnormalized weight on row a times the normal to d. -/
def rowWeight (G : Matrix) (d : Dir 5) (a : ZMod 5) : ℕ :=
  weight G (row d a).1 (row d a).2

/-- The four nonzero messages on that row line. -/
def rowCount (G : Matrix) (d : Dir 5) (j : ℕ) : ℕ :=
  ∑ a ∈ univ.erase 0, if rowWeight G d a = 5*j then 1 else 0

theorem split_count (G : Matrix) (j : ℕ) :
    coefficient G j = (if j = 0 then 1 else 0) + ∑ d, rowCount G d j := by
  have he : coefficient G j =
      ∑ r : Point 5, if weight G r.1 r.2 = 5*j then 1 else 0 := by
    rw [← sum_filter]
    simp [coefficient]
  rw [he, partition]
  have h0 : weight G (0 : Point 5).1 (0 : Point 5).2 = 0 := by simp [weight]
  rw [h0]
  have hj : 0 = 5*j ↔ j = 0 := by omega
  simp only [hj]
  rfl

theorem weight_total (G : Matrix) (d : Dir 5) (a : ZMod 5) :
    (rowWeight G d a : ℤ) = total G (row d a) := by
  simp [rowWeight, weight, total, EmptySimplexUpper.read]

theorem weight_lower {G : Matrix} (H : Tall G 6) (d : Dir 5)
    {a : ZMod 5} (ha : a ≠ 0) : 30 ≤ rowWeight G d a := by
  have he := total_ge H _ (row_ne d ha)
  rw [← weight_total] at he
  omega

theorem weight_div {G : Matrix} (H : Tall G 6) (d : Dir 5)
    (a : ZMod 5) : 5 ∣ rowWeight G d a := by
  have he : ((5 : ℕ) : ℤ) ∣ (rowWeight G d a : ℤ) := by
    rw [weight_total, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← read_sum,
      odd_sum_zero rfl H]
    simp [EmptySimplexUpper.read]
  omega

theorem weight_balance (G : Matrix) (d : Dir 5) (a : ZMod 5) :
    (rowWeight G d a : ℤ) - rowWeight G d (-a) = balance G (row d a) := by
  rw [weight_total, weight_total]
  simp only [balance, total, ← sum_sub_distrib, swing, read_row, mul_neg]

theorem weight_pair {G : Matrix} (hg : ∀ i, G i ≠ 0) (d : Dir 5)
    {a : ZMod 5} (ha : a ≠ 0) :
    rowWeight G d a + rowWeight G d (-a) + 5*(bundle G d).card = 75 := by
  have he : ∀ x : ZMod 5, x.val + (-x).val + (if x = 0 then 5 else 0) = 5 := by
    decide +kernel
  have pointwise (i : Fin 15) :
      (read (row d a) (G i)).val + (read (row d (-a)) (G i)).val +
      (if direction (G i) = d then 5 else 0) = 5 := by
    rw [read_row, read_row, mul_neg]
    have eq : coord d (G i) * a = 0 ↔ direction (G i) = d := by
      rw [mul_eq_zero, or_iff_left ha, coord_zero (hg i)]
    simpa only [eq] using he (coord d (G i)*a)
  have ht := sum_congr (s₁ := univ) rfl (fun i _ ↦ pointwise i)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, card_univ, Fintype.card_fin] at ht
  rw [mul_comm 5]
  exact ht

theorem three_count {G : Matrix} (H : Tall G 6) {d : Dir 5}
    (hm : (bundle G d).card = 3) (j : ℕ) :
    rowCount G d j = if j = 6 then 4 else 0 := by
  have hw (a : ZMod 5) (ha : a ∈ univ.erase 0) : rowWeight G d a = 30 := by
    have h := (mem_erase.mp ha).1
    have := weight_lower H d h
    have := weight_lower H d (neg_ne_zero.mpr h)
    have := weight_pair (nonzero rfl H) d h
    omega
  unfold rowCount
  calc
    _ = ∑ _a ∈ (univ.erase 0 : Finset (ZMod 5)), if j = 6 then 1 else 0 := by
      apply sum_congr rfl
      intro a ha
      simp only [hw a ha, show (30 = 5*j) ↔ j = 6 by omega]
    _ = _ := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, smul_eq_mul]
      split <;> norm_num

theorem four_rows (f : ZMod 5 → ℕ) :
    (∑ a ∈ univ.erase 0, f a) = (f 1 + f (-1)) + (f 2 + f (-2)) := by
  have eq : (univ.erase 0 : Finset (ZMod 5)) = {1,-1,2,-2} := by decide +kernel
  rw [eq, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton, add_assoc]

theorem two_count {G : Matrix} (H : Tall G 6) {d : Dir 5}
    (hm : (bundle G d).card = 2) (j : ℕ) :
    rowCount G d j = if j = 6 ∨ j = 7 then 2 else 0 := by
  let f (a : ZMod 5) : ℕ := if rowWeight G d a = 5*j then 1 else 0
  have hw (a : ZMod 5) (ha : a ≠ 0) :
      f a + f (-a) = if j = 6 ∨ j = 7 then 1 else 0 := by
    have := weight_lower H d ha
    have := weight_lower H d (neg_ne_zero.mpr ha)
    have := weight_pair (nonzero rfl H) d ha
    have := weight_div H d a
    have hh : rowWeight G d a = 30 ∨ rowWeight G d a = 35 := by omega
    unfold f
    split_ifs <;> omega
  unfold rowCount
  rw [four_rows f, hw 1 one_ne_zero, hw 2 (by decide)]
  split <;> rfl

assert_kernel_only split_count
assert_kernel_only three_count
assert_kernel_only two_count
end EmptySimplexFive
