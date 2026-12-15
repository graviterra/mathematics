import TetraStereo.Combinatorics.EmptySimplexRigidityReduction

/-! With no singletons and every repeated direction paired, only the extra
columns on triple directions contribute to the row imbalance. -/
namespace EmptySimplexRigidity
open EmptySimplexUpper Finset
variable {p n : ℕ} [Fact p.Prime]

theorem residual_direction {G : Fin n → Point p} (hg : ∀ i, G i ≠ 0)
    {d : Dir p} (ho : Opposite G d) (hd : d ∈ triples G) :
    residual G d ≠ 0 ∧ direction (residual G d) = d := by
  obtain ⟨i, hi, eq⟩ := residual_three ho (mem_filter.mp hd).2
  rw [eq]
  exact ⟨hg i, (mem_filter.mp hi).2⟩

theorem residual_inj {G : Fin n → Point p} (hg : ∀ i, G i ≠ 0)
    (hpairs : ∀ d, (bundle G d).card = 3 → Opposite G d) :
    Set.InjOn (residual G) (triples G) := by
  intro d hd e he eq
  have hdir d (hd : d ∈ triples G) :=
    (residual_direction hg (hpairs d (mem_filter.mp hd).2) hd).2
  exact (hdir _ hd).symm.trans ((congrArg direction eq).trans (hdir _ he))

private theorem pair_swing {G : Fin n → Point p} {d : Dir p} (ho : Opposite G d)
    (hm : (bundle G d).card ≤ 3) (r : Point p) :
    (∑ i ∈ bundle G d, swing (read r (G i))) = swing (read r (residual G d)) := by
  obtain ⟨i, hi, j, hj, hij, hp⟩ := ho
  let s := ((bundle G d).erase i).erase j
  have hj' : j ∈ (bundle G d).erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have hcard : s.card ≤ 1 := by
    have := card_erase_add_one hi
    have := card_erase_add_one hj'
    unfold s
    omega
  have hs : residual G d = ∑ i ∈ s, G i := by
    unfold residual
    rw [← add_sum_erase _ G hi, ← add_sum_erase _ G hj', ← add_assoc, hp, zero_add]
  have hneg : swing (read r (G i)) = -swing (read r (G j)) := by
    rw [add_eq_zero_iff_eq_neg.mp hp]
    simp [swing, EmptySimplexUpper.read, add_comm]
  rw [hs, ← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj', hneg,
    ← add_assoc, neg_add_cancel, zero_add]
  change (∑ k ∈ s, swing (read r (G k))) = _
  rcases show s.card = 0 ∨ s.card = 1 by omega with h | h
  · rw [card_eq_zero.mp h]; simp [EmptySimplexUpper.read]
  · obtain ⟨k, hk⟩ := card_eq_one.mp h
    simp [hk]

theorem balance_triples {G : Fin n → Point p}
    (hm : ∀ d, (bundle G d).card = 0 ∨ (bundle G d).card = 2 ∨ (bundle G d).card = 3)
    (hpairs : ∀ d, (bundle G d).card = 2 ∨ (bundle G d).card = 3 → Opposite G d)
    (d : Dir p) (a : ZMod p) :
    balance G (row d a) = groupSwing (triples G) (fun i ↦ coord d (residual G i)) a := by
  unfold balance groupSwing triples
  rw [← sum_fiberwise univ (fun i ↦ direction (G i)), sum_filter]
  apply sum_congr rfl
  intro e _
  change (∑ i ∈ bundle G e, swing (read (row d a) (G i))) = _
  rcases hm e with h | h | h
  · simp [card_eq_zero.mp h]
  · have hp := hpairs e (Or.inl h)
    rw [pair_swing hp (by omega), residual_two hp h]
    simp [h, EmptySimplexUpper.read]
  · have hp := hpairs e (Or.inr h)
    rw [pair_swing hp (by omega), if_pos h, read_row]

def emptyDirs (G : Fin n → Point p) : Finset (Dir p) :=
  univ.filter fun d ↦ (bundle G d).card = 0

theorem triple_count {G : Fin n → Point p} (hn : n = 2*p+5)
    (hm : ∀ d, (bundle G d).card = 0 ∨ (bundle G d).card = 2 ∨ (bundle G d).card = 3) :
    (triples G).card = 3 + 2*(emptyDirs G).card ∧ (triples G).card * 3 ≤ n := by
  have eq (d : Dir p) : ((bundle G d).card : ℤ) + (if (bundle G d).card = 0 then 2 else 0) =
      (2 : ℤ) + if (bundle G d).card = 3 then 1 else 0 := by
    rcases hm d with h | h | h <;> simp [h]
  have he := sum_congr (s₁ := univ) rfl (fun d _ ↦ eq d)
  rw [sum_add_distrib, sum_add_distrib, direction_count, ← sum_filter, ← sum_filter,
    sum_const, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
    card_univ, Fintype.card_option, ZMod.card] at he
  constructor
  · unfold triples emptyDirs
    omega
  · have hl : ((triples G).card : ℤ)*3 ≤ (n : ℤ) := by
      rw [← direction_count G, ← nsmul_eq_mul, ← sum_const]
      unfold triples
      rw [sum_filter]
      apply sum_le_sum
      intro d _
      split <;> omega
    omega

assert_kernel_only balance_triples
end EmptySimplexRigidity
