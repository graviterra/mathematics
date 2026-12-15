import TetraStereo.Combinatorics.EmptySimplexUpperMoments

/-! Recover projected multiplicities modulo three using four, three, or one evaluations. -/
namespace EmptySimplexRigidity
open EmptySimplexUpper Finset
variable {p : ℕ} [Fact p.Prime] {ι : Type*}

private def recover (f : ZMod p → ℤ) : ℤ :=
  if p = 5 then -f 2 else if p = 7 then -f 1 + f 2 + f 3 else -f 1 - f 2 - f 3 - f 5

private def bit (t : ZMod p) : ℤ :=
  (if t = 1 then 1 else 0) - if t = -1 then 1 else 0

local instance instEmptySimplexRigidityRecoveryPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instEmptySimplexRigidityRecoveryPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instEmptySimplexRigidityRecoveryPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem cert5 :
    ∀ t : ZMod 5, (3 : ℤ) ∣ bit t - recover (fun a ↦ swing (a*t)) := by decide +kernel

private theorem cert7 :
    ∀ t : ZMod 7, (3 : ℤ) ∣ bit t - recover (fun a ↦ swing (a*t)) := by decide +kernel

private theorem cert11 :
    ∀ t : ZMod 11, (3 : ℤ) ∣ bit t - recover (fun a ↦ swing (a*t)) := by decide +kernel

private theorem certificate (hp : p = 5 ∨ p = 7 ∨ p = 11) :
    ∀ t : ZMod p, (3 : ℤ) ∣ bit t - recover (fun a ↦ swing (a*t)) := by
  rcases hp with rfl | rfl | rfl
  · exact cert5
  · exact cert7
  · exact cert11

private theorem scaled_sum {S : Finset ι} {f : ι → ZMod p}
    (hp : p = 5 ∨ p = 7 ∨ p = 11)
    (h : ∀ a, (3 : ℤ) ∣ groupSwing S f a) :
    (3 : ℤ) ∣ ∑ i ∈ S, bit (f i) := by
  have hi := Finset.dvd_sum (s := S)
    (f := fun i ↦ bit (f i) - recover (fun a ↦ swing (a*f i)))
    (fun i _ ↦ certificate hp (f i))
  rw [sum_sub_distrib] at hi
  have hr : (3 : ℤ) ∣ ∑ i ∈ S, recover (fun a ↦ swing (a*f i)) := by
    have hh (a : ZMod p) : (3 : ℤ) ∣ ∑ i ∈ S, swing (a*f i) := by
      simpa only [groupSwing, mul_comm _ a] using h a
    unfold recover
    by_cases h5 : p = 5
    · simp only [if_pos h5, sum_neg_distrib]
      exact dvd_neg.mpr (hh 2)
    by_cases h7 : p = 7
    · simp only [if_neg h5, if_pos h7, sum_add_distrib, sum_neg_distrib]
      exact dvd_add (dvd_add (dvd_neg.mpr (hh 1)) (hh 2)) (hh 3)
    · simp only [if_neg h5, if_neg h7, sum_sub_distrib, sum_neg_distrib]
      exact dvd_sub (dvd_sub (dvd_sub (dvd_neg.mpr (hh 1)) (hh 2)) (hh 3)) (hh 5)
  exact (dvd_sub_left hr).mp hi

def fiber (S : Finset ι) (f : ι → ZMod p) (x : ZMod p) : Finset ι :=
  S.filter fun i ↦ f i = x

theorem signed_divisible {S : Finset ι} {f : ι → ZMod p}
    (hp : p = 5 ∨ p = 7 ∨ p = 11)
    (h : ∀ a, (3 : ℤ) ∣ groupSwing S f a) (x : ZMod p) (hx : x ≠ 0) :
    (3 : ℤ) ∣ ((fiber S f x).card : ℤ) - (fiber S f (-x)).card := by
  have hs (a : ZMod p) : (3 : ℤ) ∣ groupSwing S (fun i ↦ f i / x) a := by
    simpa only [groupSwing, div_eq_mul_inv, mul_assoc] using h (x⁻¹*a)
  have hi := scaled_sum hp hs
  have he1 (y : ZMod p) : y / x = 1 ↔ y = x := by rw [div_eq_iff hx, one_mul]
  have he2 (y : ZMod p) : y / x = -1 ↔ y = -x := by rw [div_eq_iff hx, neg_one_mul]
  simp only [bit, he1, he2, sum_sub_distrib, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one] at hi
  exact hi


private theorem enough {S : Finset ι} {f : ι → ZMod p}
    (h : groupSwing S f 1 ^ 2 = (3*(p : ℤ))^2) : 3 < S.card := by
  by_contra! hs
  have hm : ((S.card : ℤ) * (p-1 : ℤ)) ≤ 3 * ((p : ℤ)-1) :=
    mul_le_mul_of_nonneg_right (by omega) (by have := (Fact.out : p.Prime).pos; omega)
  have hr : groupSwing S f 1 ≤ (S.card : ℤ) * (p-1 : ℤ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i _
    have := ZMod.val_lt (f i*1)
    unfold swing
    omega
  have hl : (S.card : ℤ) * (1-(p : ℤ)) ≤ groupSwing S f 1 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i _
    have := ZMod.val_lt (-(f i*1))
    unfold swing
    omega
  have lt : 0 < 3*(p : ℤ) - groupSwing S f 1 := by linarith
  have gt : 0 < 3*(p : ℤ) + groupSwing S f 1 := by linarith
  nlinarith only [h, mul_pos lt gt]

/-- At 5, 7, or 11, an odd list of at most nine nonzero projections
saturating all the upper bounds must have nine members. Each value occurs at
least three times. The proof removes cancelling pairs by strong induction. -/
theorem sharp_projections {S : Finset ι} {f : ι → ZMod p}
    (hp : p = 5 ∨ p = 7 ∨ p = 11) (hn : S.card ≤ 9) (ho : S.card % 2 = 1)
    (hf : ∀ i ∈ S, f i ≠ 0)
    (h : ∀ a, a ≠ 0 → groupSwing S f a ^ 2 = (3*(p : ℤ))^2) :
    S.card = 9 ∧ ∀ i ∈ S, 3 ≤ (fiber S f (f i)).card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have no_opp (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) : f j ≠ -(f i) := by
      intro hop
      have hij : j ≠ i := by
        rintro rfl
        have h2 : (2 : ZMod p) ≠ 0 := by
          have ht : 2 < p := by omega
          have hz := ZMod.val_natCast_of_lt ht
          norm_num at hz
          intro he
          rw [he, ZMod.val_zero] at hz
          contradiction
        exact mul_ne_zero h2 (hf j hi) (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hop)
      let s := (S.erase i).erase j
      have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hij, hj⟩
      have hs : s.card + 2 = S.card := by
        have := card_erase_add_one hi
        have := card_erase_add_one hj'
        unfold s
        omega
      have hsub : s ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have hlt : s ⊂ S := ⟨hsub, fun h' ↦ by have := card_le_card h'; omega⟩
      have heq (a : ZMod p) : groupSwing S f a = groupSwing s f a := by
        unfold groupSwing
        rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj', hop]
        have neg : swing (-(f i)*a) = -swing (f i*a) := by simp [swing]
        rw [neg, ← add_assoc, add_neg_cancel, zero_add]
      have hr := ih s hlt (by omega) (by omega) (fun k hk ↦ hf k (hsub hk))
        (fun a ha ↦ by rw [← heq]; exact h a ha)
      omega
    have hdiv (a : ZMod p) : (3 : ℤ) ∣ groupSwing S f a := by
      by_cases h0 : a = 0
      · simp [h0, groupSwing]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h a h0) with he | he <;> rw [he] <;> simp
    have hall (x : ZMod p) (hx : x ∈ S.image f) : 3 ∣ (fiber S f x).card := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hempty : fiber S f (-(f i)) = ∅ := by
        ext j
        simp only [fiber, mem_filter, notMem_empty, iff_false]
        exact fun hh ↦ no_opp i hi j hh.1 hh.2
      have hh := signed_divisible hp hdiv (f i) (hf i hi)
      rw [hempty, card_empty, Int.natCast_zero, sub_zero] at hh
      omega
    constructor
    · have hc : 3 ∣ S.card := by
        rw [card_eq_sum_card_image f S]
        exact dvd_sum hall
      have := enough (h 1 one_ne_zero)
      omega
    · intro i hi
      have hv := hall (f i) (mem_image_of_mem _ hi)
      have hpos : 0 < (fiber S f (f i)).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩
      omega

assert_kernel_only signed_divisible
assert_kernel_only sharp_projections
end EmptySimplexRigidity
