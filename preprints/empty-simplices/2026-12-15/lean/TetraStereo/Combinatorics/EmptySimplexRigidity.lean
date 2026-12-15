import TetraStereo.Combinatorics.EmptySimplexRigidityResidual

/-!
# Rigidity of the sharp rank-two bound

For the even bound every direction is an opposite pair. At the sharp odd bound
the standard case consists of the same pairs plus three nonzero columns on three
distinct directions, summing to zero. No field-sum assumption is needed.
-/
namespace EmptySimplexRigidity
open EmptySimplexUpper Finset
variable {p n : ℕ} [Fact p.Prime]

/-- The sharp even bound leaves exactly one opposite pair on every projective direction. -/
theorem even_rigidity (G : Fin n → Point p) (hn : n = 2*p+2) (H : Tall G p) :
    (∀ i, G i ≠ 0) ∧ ∀ d, (bundle G d).card = 2 ∧ Opposite G d := by
  have hle d (_ : d ∈ univ) : ((bundle G d).card : ℤ) ≤ 2 := by
    have := bundle_le (G := G) hn H d
    omega
  have he : (∑ d, ((bundle G d).card : ℤ)) = ∑ _d : Dir p, (2 : ℤ) := by
    rw [direction_count]
    simp [Dir, Fintype.card_option, ZMod.card, hn, mul_comm]
    ring
  have hm (d : Dir p) : (bundle G d).card = 2 := by
    have := (sum_eq_sum_iff_of_le hle).mp he d (mem_univ d)
    omega
  have hg (i : Fin n) : G i ≠ 0 := by
    intro hi
    let d : Dir p := some 0
    obtain ⟨r, hr, hk⟩ := has_annihilator d
    have hS : ∀ j ∈ insert i (bundle G d), read r (G j) = 0 := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp [hi, EmptySimplexUpper.read]
      · exact killed hk j hj
    have hb := (support hn H r hr _ hS).1
    have hi' : i ∉ bundle G d := by simp [bundle, d, hi, direction]
    rw [card_insert_of_notMem hi', hm] at hb
    omega
  have ht := moment_tight hn H hg (by simp [hm, oddWeight])
  exact ⟨hg, fun d ↦ ⟨hm d, ht.2 d (Or.inl (hm d))⟩⟩

def triples (G : Fin n → Point p) : Finset (Dir p) :=
  univ.filter fun d ↦ (bundle G d).card = 3

/-- The three extra columns are the vector sums of the three exceptional bundles.
Their three different directions imply that any two of them are independent. -/
def Standard (G : Fin n → Point p) : Prop :=
  (∀ i, G i ≠ 0) ∧ (∀ d, ((bundle G d).card = 2 ∨ (bundle G d).card = 3) ∧ Opposite G d) ∧
  (triples G).card = 3 ∧ (∀ d ∈ triples G, ∃ i ∈ bundle G d, residual G d = G i) ∧
  ∑ d ∈ triples G, residual G d = 0

theorem standard_of_counts {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1))
    (hc : ∀ d, (bundle G d).card = 2 ∨ (bundle G d).card = 3) : Standard G := by
  have hg := nonzero hn H
  have he : (∑ d, cost p (bundle G d).card) = 0 := by
    exact (sum_congr rfl (fun d _ ↦ cost_standard _ (hc d))).trans (baseline_sum G hn)
  unfold cost at he
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, sub_eq_zero] at he
  have hp d := (moment_tight (show n = 2*(p+1)+3 by omega) H hg (by simpa using he)).2 d (hc d)
  refine ⟨hg, fun d ↦ ⟨hc d, hp d⟩, ?_, ?_, ?_⟩
  · have eq : ((triples G).card : ℤ) = ∑ d, (((bundle G d).card : ℤ) - 2) := by
      calc
        _ = ∑ d, if (bundle G d).card = 3 then (1 : ℤ) else 0 := by
          rw [← sum_filter]
          simp [triples]
        _ = _ := by
          apply sum_congr rfl
          intro d _
          rcases hc d with h | h <;> simp [h]
    rw [sum_sub_distrib, direction_count, sum_const, card_univ, Fintype.card_option,
      ZMod.card, nsmul_eq_mul] at eq
    omega
  · intro d hd
    exact residual_three (hp d) (mem_filter.mp hd).2
  · rw [← odd_sum_zero hn H, ← residual_sum]
    apply sum_subset (subset_univ _)
    intro d _ hd
    have hm : (bundle G d).card ≠ 3 := fun h ↦ hd (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact residual_two (hp d) ((hc d).resolve_right hm)

/-- Odd rigidity for primes 2, 3 and every prime greater than 11. -/
theorem odd_rigidity (G : Fin n → Point p) (hn : n = 2*p+5) (H : Tall G (p+1))
    (hp : p ≤ 3 ∨ 11 < p) : Standard G :=
  standard_of_counts hn H (standard_counts hn H hp)

assert_kernel_only even_rigidity
assert_kernel_only odd_rigidity
end EmptySimplexRigidity
