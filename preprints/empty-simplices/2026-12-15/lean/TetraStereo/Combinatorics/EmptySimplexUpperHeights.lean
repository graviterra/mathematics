import TetraStereo.Combinatorics.EmptySimplexUpperDirections

/-! The height hypothesis bounds the row imbalance, including rows with zero positions. -/
namespace EmptySimplexUpper
open Finset
variable {p n a s : ℕ} [Fact p.Prime]

def Tall (G : Fin n → Point p) (a : ℕ) : Prop :=
  ∀ x y : ZMod p, x ≠ 0 ∨ y ≠ 0 →
    a*p ≤ ∑ i, (x * (G i).1 + y * (G i).2).val

def total (G : Fin n → Point p) (r : Point p) : ℤ :=
  ∑ i, ((read r (G i)).val : ℤ)

theorem total_ge {G : Fin n → Point p} (H : Tall G a) (r : Point p) (hr : r ≠ 0) :
    (a : ℤ)*p ≤ total G r := by
  have h : r.1 ≠ 0 ∨ r.2 ≠ 0 := or_iff_not_imp_left.mpr fun h₁ h₂ ↦
    hr (Prod.ext (not_not.mp h₁) h₂)
  have h' := Int.ofNat_le.mpr (H r.1 r.2 h)
  simpa [total, read] using h'

theorem total_both (G : Fin n → Point p) (r : Point p) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, read r (G i) = 0) :
    total G r + total G (-r) + S.card * (p : ℤ) ≤ n * (p : ℤ) := by
  have aux (x : ZMod p) : (x.val : ℤ) + (-x).val ≤ p := by
    by_cases hx : x = 0
    · simp [hx]
    · haveI : NeZero x := ⟨hx⟩
      rw [ZMod.val_neg_of_ne_zero]
      have := x.val_lt
      omega
  have neg (b : Point p) : read (-r) b = -(read r b) := by
    simp [read, add_comm]
  have inS : (∑ i, if i ∈ S then (p : ℤ) else 0) = S.card * (p : ℤ) := by
    rw [← sum_filter]
    simp
  unfold total
  rw [← inS, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin n, (p : ℤ) := by
      apply sum_le_sum
      intro i _
      rw [neg]
      by_cases hi : i ∈ S
      · simp [hi, hS i hi]
      · simpa [hi] using aux (read r (G i))
    _ = _ := by simp

theorem support {G : Fin n → Point p} (hn : n = 2*a+s) (H : Tall G a)
    (r : Point p) (hr : r ≠ 0) (S : Finset (Fin n)) (hS : ∀ i ∈ S, read r (G i) = 0) :
    S.card ≤ s ∧ balance G r ^ 2 ≤ (p : ℤ)^2 * ((s : ℤ) - S.card)^2 := by
  have h1 := total_ge H r hr
  have h2 := total_ge H (-r) (neg_ne_zero.mpr hr)
  have ht := total_both G r S hS
  have hN : (n : ℤ) = 2*a+s := by omega
  rw [hN] at ht
  have eq : balance G r = total G r - total G (-r) := by
    have neg (b : Point p) : read (-r) b = -(read r b) := by simp [read, add_comm]
    simp only [balance, total, neg, swing, sum_sub_distrib]
  constructor
  · have h0 : 0 < (p : ℤ) := by have := (Fact.out : p.Prime).pos; omega
    have h3 : (S.card : ℤ)*p ≤ s*(p : ℤ) := by linarith
    exact Int.ofNat_le.mp (le_of_mul_le_mul_right h3 h0)
  · have h3 : 0 ≤ p * ((s : ℤ) - S.card) - balance G r := by linarith
    have h4 : 0 ≤ p * ((s : ℤ) - S.card) + balance G r := by linarith
    linarith [mul_nonneg h3 h4]

theorem killed {G : Fin n → Point p} {r : Point p} {d : Dir p}
    (h : project d r = 0) : ∀ i ∈ bundle G d, read r (G i) = 0 := by
  intro i hi
  rw [read_factor, (mem_filter.mp hi).2, h, mul_zero]

theorem bundle_le {G : Fin n → Point p} (hn : n = 2*a+s) (H : Tall G a)
    (d : Dir p) : (bundle G d).card ≤ s := by
  obtain ⟨r, hr, h⟩ := has_annihilator d
  exact (support hn H r hr (bundle G d) (killed h)).1

theorem zero_column {G : Fin n → Point p} (hn : n = 2*a+3) (H : Tall G a)
    (i : Fin n) (hi : G i = 0) : (n : ℤ) ≤ 2*(p+1 : ℤ) + 1 := by
  rw [← direction_count G]
  calc
    _ ≤ ∑ d : Dir p, ((2 : ℤ) + if d = direction (G i) then 1 else 0) := by
      apply sum_le_sum
      intro d _
      by_cases hd : d = direction (G i)
      · rw [if_pos hd]
        have := bundle_le hn H d
        omega
      · rw [if_neg hd]
        obtain ⟨r, hr, hk⟩ := has_annihilator d
        have hS : ∀ j ∈ insert i (bundle G d), read r (G j) = 0 := by
          intro j hj
          rcases mem_insert.mp hj with rfl | hj
          · simp [hi, read]
          · exact killed hk j hj
        have hb := (support hn H r hr _ hS).1
        have hi' : i ∉ bundle G d := fun hh ↦ hd (mem_filter.mp hh).2.symm
        rw [card_insert_of_notMem hi'] at hb
        omega
    _ = _ := by
      rw [sum_add_distrib]
      simp [Dir, Fintype.card_option, ZMod.card, mul_comm]

/-- Count one nonzero row fiber of a projective form. -/
private theorem fibers (d : Dir p) (b : ℤ) :
    (∑ r : Point p, if project d r = 0 ∧ r ≠ 0 then b else 0) = ((p : ℤ)-1)*b := by
  have ht : project d 0 = 0 := by cases d <;> simp [project]
  have h (r : Point p) : (if project d r = 0 ∧ r ≠ 0 then b else 0) =
      (if project d r = 0 then b else 0) - if r = 0 then b else 0 := by
    by_cases hr : r = 0
    · simp [hr, ht]
    · simp [hr]
  simp_rw [h]
  rw [sum_sub_distrib, pull_one d (fun x ↦ if x = 0 then b else 0)]
  simp [sub_mul]

theorem balance_upper {G : Fin n → Point p} (hn : n = 2*a+s) (H : Tall G a) :
    (∑ r, balance G r ^ 2) ≤
      ((p : ℤ)^2*(p-1)) * ∑ d, ((s : ℤ) - (bundle G d).card)^2 := by
  let w (d : Dir p) := (p : ℤ)^2 * ((s : ℤ) - (bundle G d).card)^2
  have nonneg (d : Dir p) : 0 ≤ w d := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ ∑ r : Point p, ∑ d : Dir p,
        if project d r = 0 ∧ r ≠ 0 then w d else 0 := by
      apply sum_le_sum
      intro r _
      by_cases hr : r = 0
      · simp [hr, balance, read]
      obtain ⟨d, hd⟩ := exists_killed r
      have aux (e : Dir p) (_he : e ∈ univ) :
          0 ≤ if project e r = 0 ∧ r ≠ 0 then w e else 0 := by
        split
        · exact nonneg e
        · exact le_rfl
      apply le_trans _ (single_le_sum aux (mem_univ d))
      rw [if_pos ⟨hd, hr⟩]
      exact (support hn H r hr _ (killed hd)).2
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro d _
      rw [fibers]
      unfold w
      ring

assert_kernel_only support
assert_kernel_only balance_upper
end EmptySimplexUpper
