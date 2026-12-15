import TetraStereo.Combinatorics.EmptySimplexRigidityDifference

/-! Recover opposite pairs from equality of the individual direction moments. -/
namespace EmptySimplexRigidity
open EmptySimplexUpper Finset
variable {p : ℕ} [Fact p.Prime] {ι : Type*}

private theorem odd_separation (S : Finset ι) (b : ι → ZMod p)
    (hb : ∀ i ∈ S, b i ≠ 0) (hm : S.card = 1 ∨ S.card = 3) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∀ x, groupSwing S b x = swing (u*x) ∨
      groupSwing S b x ≤ -(p : ℤ) ∨ p ≤ groupSwing S b x := by
  let c : ZMod p := ∑ i ∈ S, b i
  let u : ZMod p := if c = 0 then 1 else c
  have hu : u ≠ 0 := by simp [u]; split <;> simp_all
  refine ⟨u, hu, ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x; simp [groupSwing]
  let L : ℤ := ∑ i ∈ S, ((b i * x).val : ℤ)
  have hL : (L : ZMod p) = c*x := by
    unfold L c
    rw [Int.cast_sum, sum_mul]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdiv : (p : ℤ) ∣ L - (c*x).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, hL, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨q,hq⟩ := hdiv
  have eval : groupSwing S b x = 2 * L - (S.card : ℤ) * p := by
    unfold groupSwing L
    rw [mul_sum]
    calc
      _ = ∑ i ∈ S, (2 * ((b i * x).val : ℤ) - p) :=
        sum_congr rfl fun i hi ↦ swing_val _ (mul_ne_zero (hb i hi) hx)
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have ev : groupSwing S b x = 2 * (c*x).val + (2*q - (S.card : ℤ)) * (p : ℤ) := by
    rw [eval]
    linarith
  have h1 : (u*x).val < p := ZMod.val_lt _
  have h2 : (c*x).val < p := ZMod.val_lt _
  rw [swing_val (u*x) (mul_ne_zero hu hx), ev]
  have split : 2*q - (S.card : ℤ) = -1 ∨
      2*q - (S.card : ℤ) ≤ -3 ∨ 1 ≤ 2*q - (S.card : ℤ) := by omega
  rcases split with h | h | h
  · rw [h]
    by_cases hc : c = 0
    · right; left; simp [hc]
    · left; simp [u, hc, sub_eq_add_neg]
  · right; left
    have he := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg p)
    omega
  · right; right
    have he := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg p)
    omega


private theorem odd_exact (S : Finset ι) (b : ι → ZMod p)
    (hb : ∀ i ∈ S, b i ≠ 0) (hm : S.card = 3)
    (he : 3 * ∑ x, groupSwing S b x ^ 2 = (p : ℤ)*(p-1)*(p-2)) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∀ x, groupSwing S b x = swing (u*x) := by
  obtain ⟨u, hu, h⟩ := odd_separation S b hb (Or.inr hm)
  refine ⟨u, hu, ?_⟩
  have hi (x : ZMod p) : groupSwing S b x = swing (u*x) ∨
      swing (u*x)^2 < groupSwing S b x ^ 2 := by
    by_cases hx : x = 0
    · subst x; simp [groupSwing]
    have hlt := ZMod.val_lt (u*x)
    have hp := ZMod.val_pos.mpr (mul_ne_zero hu hx)
    have l : -(p : ℤ) < swing (u*x) := by rw [swing_val _ (mul_ne_zero hu hx)]; omega
    have r : swing (u*x) < (p : ℤ) := by rw [swing_val _ (mul_ne_zero hu hx)]; omega
    rcases h x with hh | hh | hh
    · exact Or.inl hh
    · right
      nlinarith only [mul_pos (show 0 < -groupSwing S b x + swing (u*x) by omega)
        (show 0 < -groupSwing S b x - swing (u*x) by omega)]
    · right
      nlinarith only [mul_pos (show 0 < groupSwing S b x + swing (u*x) by omega)
        (show 0 < groupSwing S b x - swing (u*x) by omega)]
  have hs : (∑ x, swing (u*x)^2) = ∑ x, groupSwing S b x ^ 2 := by
    rw [scale_equiv u hu (fun x ↦ swing x ^ 2)]
    linarith [swing_energy (p := p)]
  have cmp (x : ZMod p) (_ : x ∈ univ) : swing (u*x)^2 ≤ groupSwing S b x ^ 2 := by
    rcases hi x with hh | hh
    · rw [hh]
    · exact hh.le
  intro x
  exact (hi x).resolve_right (not_lt_of_ge (sum_eq_sum_iff_of_le cmp |>.mp hs x (mem_univ x)).ge)

/-- Equality in the per-direction energy estimate forces an opposite pair
whenever the direction occurs twice or three times. -/
theorem energy_pair (S : Finset ι) (b : ι → ZMod p)
    (hb : ∀ i ∈ S, b i ≠ 0) (hm : S.card = 2 ∨ S.card = 3)
    (he : 3 * ∑ x, groupSwing S b x ^ 2 =
      oddWeight S.card * ((p : ℤ)*(p-1)*(p-2))) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ b i + b j = 0 := by
  classical
  rcases hm with h2 | h3
  · simp [h2, oddWeight] at he
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun x (_ : x ∈ univ) ↦ sq_nonneg (groupSwing S b x))).mp he 1 (mem_univ 1)
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h2
    have hi := hb i (by simp)
    have hj := hb j (by simp)
    have hs : groupSwing {i,j} b 1 = 0 := by nlinarith only [hz]
    simp only [groupSwing, sum_insert (show i ∉ ({j} : Finset ι) by simp [hij]),
      sum_singleton, mul_one, swing_val (b i) hi, swing_val (b j) hj] at hs
    have ht : (b i).val + (b j).val = p := by omega
    refine ⟨i, by simp, j, by simp, hij, ?_⟩
    have := congrArg (Nat.cast : ℕ → ZMod p) ht
    simpa using this
  · simp [h3, oddWeight] at he
    obtain ⟨u, hu, h⟩ := odd_exact S b hb h3 he
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.mp h3
    have hi := hb i (by simp)
    have hj := hb j (by simp)
    have hk := hb k (by simp)
    have hh (x : ZMod p) :
        swing (b i*x) + swing (b j*x) + swing (b k*x) + swing ((-u)*x) = 0 := by
      have hx := h x
      simp [groupSwing, hij, hik, hjk] at hx
      have hneg : swing ((-u)*x) = -swing (u*x) := by simp [swing]
      rw [hneg, add_assoc (swing (b i*x)), hx, add_neg_cancel]
    rcases four_cancellation hi hj hk (neg_ne_zero.mpr hu) hh with h | h | h
    · exact ⟨j, by simp, k, by simp, hjk, h⟩
    · exact ⟨i, by simp, k, by simp, hik, h⟩
    · exact ⟨i, by simp, j, by simp, hij, h⟩

assert_kernel_only energy_pair
end EmptySimplexRigidity
