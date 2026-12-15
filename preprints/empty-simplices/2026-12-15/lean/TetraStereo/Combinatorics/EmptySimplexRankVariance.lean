import TetraStereo.Combinatorics.EmptySimplexRankAverage

/-! A variance inequality with exact integer factors and explicit treatment of the zero row. -/
namespace EmptySimplexRank
open Finset EmptySimplexUpper
variable {A ι : Type*} [AddCommGroup A] [Fintype A] {p a s : ℕ} [Fact p.Prime]

def High (S : Finset ι) (f : ι → A →+ ZMod p) (a : ℕ) : Prop :=
  ∀ x : A, x ≠ 0 → a*p ≤ ∑ i ∈ S, (f i x).val

def zeros (S : Finset ι) (f : ι → A →+ ZMod p) (x : A) : ℤ :=
  ∑ i ∈ S, if f i x = 0 then 1 else 0

def weight (S : Finset ι) (f : ι → A →+ ZMod p) (x : A) : ℤ :=
  ∑ i ∈ S, ((f i x).val : ℤ)

omit [Fintype A] in
theorem height {S : Finset ι} {f : ι → A →+ ZMod p} (H : High S f a) {x : A}
    (hx : x ≠ 0) : a * (p : ℤ) ≤ weight S f x := by
  simpa [weight] using Int.ofNat_le.mpr (H x hx)

omit [Fintype A] in
theorem height_pair (S : Finset ι) (f : ι → A →+ ZMod p) (x : A) :
    weight S f x + weight S f (-x) + zeros S f x * p = S.card * (p : ℤ) := by
  have he (y : ZMod p) :
      (y.val : ℤ) + (-y).val + (if y = 0 then 1 else 0) * (p : ℤ) = p := by
    by_cases hy : y = 0
    · simp [hy]
    · haveI : NeZero y := ⟨hy⟩
      rw [if_neg hy, ZMod.val_neg_of_ne_zero, zero_mul]
      have := y.val_lt
      omega
  unfold weight zeros
  rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  simp only [map_neg, he, sum_const, nsmul_eq_mul]

omit [Fintype A] in
theorem zero_nonneg (S : Finset ι) (f : ι → A →+ ZMod p) (x : A) :
    0 ≤ zeros S f x := sum_nonneg fun _ _ ↦ by split <;> decide

omit [Fintype A] in
theorem length_ge {S : Finset ι} {f : ι → A →+ ZMod p} (H : High S f a)
    {x : A} (hx : x ≠ 0) : 2*a ≤ S.card := by
  have h1 := height H hx
  have h2 := height H (neg_ne_zero.mpr hx)
  have hz := mul_nonneg (zero_nonneg S f x) (Int.natCast_nonneg p)
  have hp : 0 < (p : ℤ) := by have := (Fact.out : p.Prime).pos; omega
  have he : (2 : ℤ)*a*p ≤ S.card * (p : ℤ) := by linarith [height_pair S f x]
  have := le_of_mul_le_mul_right he hp
  omega

omit [Fintype A] in
theorem one_variance {S : Finset ι} {f : ι → A →+ ZMod p} (H : High S f a)
    (hn : S.card = 2*a+s) {x : A} (hx : x ≠ 0) :
    net S f x ^ 2 + (p : ℤ)^2*s*zeros S f x ≤ (p : ℤ)^2*s^2 := by
  have h1 := height H hx
  have h2 := height H (neg_ne_zero.mpr hx)
  have ht := height_pair S f x
  have hcard : (S.card : ℤ) = 2*a+s := by omega
  rw [hcard] at ht
  have eq : net S f x = weight S f x - weight S f (-x) := by
    simp only [net, swing, map_neg, weight, sum_sub_distrib]
  have lo : 0 ≤ (s - zeros S f x)*p - net S f x := by linarith
  have hi : 0 ≤ (s - zeros S f x)*p + net S f x := by linarith
  have hn0 := mul_nonneg (mul_nonneg (zero_nonneg S f x) (Int.natCast_nonneg p))
    (add_nonneg lo hi)
  linarith [mul_nonneg lo hi]

theorem total_zeros (S : Finset ι) (f : ι → A →+ ZMod p)
    (hf : ∀ i ∈ S, Function.Surjective (f i)) :
    p * (∑ x, zeros S f x) = (S.card : ℤ) * Fintype.card A := by
  unfold zeros
  rw [sum_comm, mul_sum]
  calc
    _ = ∑ _i ∈ S, (Fintype.card A : ℤ) := by
      apply sum_congr rfl
      intro i hi
      simpa [ZMod.card] using uniform (f i) (hf i hi) (fun y ↦ if y = 0 then 1 else 0)
    _ = _ := by simp

theorem net_upper {S : Finset ι} {f : ι → A →+ ZMod p} (H : High S f a)
    (hn : S.card = 2*a+s) (hf : ∀ i ∈ S, Function.Surjective (f i)) :
    (∑ x, net S f x ^ 2) + (p : ℤ)*s*S.card*Fintype.card A ≤
      (Fintype.card A : ℤ)*p^2*s^2 + (p : ℤ)^2*s*S.card := by
  classical
  have h (x : A) :
      net S f x ^ 2 + (p : ℤ)^2*s*zeros S f x ≤
      (p : ℤ)^2*s^2 + if x = 0 then (p : ℤ)^2*s*S.card else 0 := by
    by_cases hx : x = 0
    · subst x
      simp only [net, zeros, map_zero, swing_zero, sum_const_zero, if_true,
        sum_const, nsmul_eq_mul, mul_one, zero_pow (by decide : 2 ≠ 0), zero_add]
      linarith [mul_nonneg (sq_nonneg (p : ℤ)) (sq_nonneg (s : ℤ))]
    · rw [if_neg hx, add_zero]
      exact one_variance H hn hx
  have htotal := sum_le_sum (s := univ) (fun x _ ↦ h x)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ,
      sum_ite_eq', if_pos (mem_univ _)] at htotal
  have he := congrArg (fun z : ℤ ↦ (p : ℤ)*s*z) (total_zeros S f hf)
  linarith

assert_kernel_only net_upper
end EmptySimplexRank
