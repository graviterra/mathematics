import TetraStereo.Combinatorics.EmptySimplexRigiditySlack

/-! Accounting for empty directions and cancellation of opposite pairs. -/
namespace EmptySimplexRigidity
open EmptySimplexUpper Finset
open scoped Classical
variable {p n : ℕ} [Fact p.Prime]

theorem coord_nonzero_of_empty {G : Fin n → Point p} (hg : ∀ i, G i ≠ 0)
    {d : Dir p} (he : (bundle G d).card = 0) (i : Fin n) : coord d (G i) ≠ 0 := by
  intro h
  have hi : i ∈ bundle G d := mem_filter.mpr ⟨mem_univ _, (coord_zero (hg i)).mp h⟩
  rw [card_eq_zero.mp he] at hi
  exact notMem_empty _ hi

theorem gap_neg (G : Fin n → Point p) (d : Dir p) (a : ZMod p) :
    gap G d (-a) = gap G d a := by
  have h : balance G (row d (-a)) = -balance G (row d a) := by
    unfold balance
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp [read_row, swing]
  rw [gap, gap, h, neg_sq]

theorem gap_empty {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1))
    {d : Dir p} (he : (bundle G d).card = 0) {a : ZMod p} (ha : a ≠ 0) :
    gap G d a = 0 ∨ gap G d a = 8*(p : ℤ)^2 := by
  have h0 : (p : ℤ) ∣ total G (row d a) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← read_sum, odd_sum_zero hn H]
    simp [EmptySimplexUpper.read]
  obtain ⟨q, hq⟩ := h0
  have hs : balance G (row d a) = (2*q - (n : ℤ)) * (p : ℤ) := by
    have h : balance G (row d a) = 2 * total G (row d a) - (n : ℤ) * p := by
      unfold total
      rw [mul_sum]
      calc
        _ = ∑ i, (2 * ((read (row d a) (G i)).val : ℤ) - p) := by
          apply sum_congr rfl
          intro i _
          apply swing_val
          rw [read_row]
          exact mul_ne_zero (coord_nonzero_of_empty (nonzero hn H) he i) ha
        _ = _ := by rw [sum_sub_distrib]; simp
    rw [h, hq]
    ring
  have hnn := gap_nonneg hn H d a ha
  unfold gap at hnn ⊢
  rw [hs, he, Int.natCast_zero, sub_zero, mul_pow, mul_comm ((2*q-(n : ℤ))^2)] at hnn ⊢
  have hpos : 0 < (p : ℤ)^2 := pow_pos (by have := (Fact.out : p.Prime).pos; omega) 2
  have hc := le_of_mul_le_mul_left (sub_nonneg.mp hnn) hpos
  have hi : 2*q - (n : ℤ) ≤ 3 := by
    by_contra! h
    nlinarith
  have hl : -3 ≤ 2*q - (n : ℤ) := by
    by_contra! h
    nlinarith
  rcases show 2*q - (n : ℤ) = -3 ∨ 2*q - (n : ℤ) = -1 ∨
      2*q - (n : ℤ) = 1 ∨ 2*q - (n : ℤ) = 3 by omega with h | h | h | h
  · left; rw [h]; ring
  · right; rw [h]; ring
  · right; rw [h]; ring
  · left; rw [h]; ring

theorem U_lower {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1))
    (hp : 2 < p) {d : Dir p} (he : (bundle G d).card = 0)
    {a : ZMod p} (ha : a ≠ 0) (h : gap G d a ≠ 0) : 48*(p : ℤ)^2 ≤ U G d := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hz := ZMod.val_natCast_of_lt hp
    norm_num at hz
    intro h₀
    rw [h₀, ZMod.val_zero] at hz
    contradiction
  have hn' : a ≠ -a := by
    intro hh
    exact mul_ne_zero h2 ha (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hh)
  have heq := (gap_empty hn H he ha).resolve_left h
  have hsub : ({a,-a} : Finset (ZMod p)) ⊆ univ.erase 0 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_erase.mpr ⟨ha,mem_univ _⟩
    · rw [mem_singleton.mp hx]
      exact mem_erase.mpr ⟨neg_ne_zero.mpr ha,mem_univ _⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := gap G d) hsub
    (fun x hx _ ↦ gap_nonneg hn H d x (mem_erase.mp hx).1)
  rw [sum_insert (by simp [hn']), sum_singleton, gap_neg, heq] at hle
  unfold U
  linarith

theorem reduction {G : Fin n → Point p} (_hn : n = 2*p+5) (_H : Tall G (p+1)) :
    ∃ E : Finset (Fin n), E.card + 2*(univ.filter (Opposite G)).card = n ∧
      ∀ d a, balance G (row d a) = groupSwing E (fun i ↦ coord d (G i)) a := by
  have per (d : Dir p) : ∃ s ⊆ bundle G d,
      s.card + (if Opposite G d then 2 else 0) = (bundle G d).card ∧
      ∀ r : Point p, (∑ i ∈ bundle G d, swing (read r (G i))) =
        ∑ i ∈ s, swing (read r (G i)) := by
    by_cases ho : Opposite G d
    · rw [if_pos ho]
      obtain ⟨i, hi, j, hj, hij, hp⟩ := ho
      let s := ((bundle G d).erase i).erase j
      have hj' : j ∈ (bundle G d).erase i := mem_erase.mpr ⟨hij.symm, hj⟩
      refine ⟨s, (erase_subset _ _).trans (erase_subset _ _), ?_, ?_⟩
      · have := card_erase_add_one hi
        have := card_erase_add_one hj'
        unfold s
        omega
      · intro r
        have hneg : swing (read r (G i)) = -swing (read r (G j)) := by
          rw [add_eq_zero_iff_eq_neg.mp hp]
          simp [swing, EmptySimplexUpper.read, add_comm]
        rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj', hneg,
          ← add_assoc, neg_add_cancel, zero_add]
    · exact ⟨bundle G d, Subset.rfl, by simp [ho], fun _ ↦ rfl⟩
  choose s hsub hc he using per
  let E := univ.filter fun i ↦ i ∈ s (direction (G i))
  have hf (d : Dir p) : (E.filter fun i ↦ direction (G i) = d) = s d := by
    ext i
    simp only [E, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2 ▸ h.1, fun hi ↦ by
      have hd := (mem_filter.mp (hsub d hi)).2
      exact ⟨by rw [hd]; exact hi,hd⟩⟩
  refine ⟨E, ?_, ?_⟩
  · have hE : E.card = ∑ d, (s d).card := by
      rw [card_eq_sum_card_fiberwise (f := fun i ↦ direction (G i)) (t := univ)
        (fun _ _ ↦ mem_univ _)]
      simp_rw [hf]
    have hN : n = ∑ d, (bundle G d).card := by
      simpa [bundle] using (card_eq_sum_card_fiberwise (s := univ)
        (f := fun i ↦ direction (G i)) (t := univ) (fun _ _ ↦ mem_univ _))
    have ht := sum_congr (s₁ := univ) rfl (fun d _ ↦ hc d)
    rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_comm] at ht
    rw [hE]
    exact ht.trans hN.symm
  · intro d a
    unfold balance groupSwing
    rw [← sum_fiberwise univ (fun i ↦ direction (G i)),
      ← sum_fiberwise E (fun i ↦ direction (G i))]
    apply sum_congr rfl
    intro e _
    rw [hf]
    exact (he e (row d a)).trans (by simp only [read_row])

assert_kernel_only U_lower
assert_kernel_only reduction
end EmptySimplexRigidity
