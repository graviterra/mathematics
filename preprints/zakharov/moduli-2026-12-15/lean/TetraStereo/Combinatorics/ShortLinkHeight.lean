import TetraStereo.Combinatorics.ShortLinkDigit
import TetraStereo.Combinatorics.ShortLinkLift

/-!
# An explicit height bound at composite moduli

Remove one prime factor at a time from the required divisibility.
A modular affine expression for a row leaves an integral residual
after division by that prime. The residual is still rational affine,
so the same argument applies even when prime factors repeat.
-/
namespace Zakharov.Link
open EmptySimplexPacking Finset
variable {ι : Type} {n d : ℕ}

def Large (n : ℕ) : Prop := 1 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → 2^1048576 < p

theorem lift_sum (hn : 0 < n) (X : Configuration ι d) (g : Fin n → ι)
    (hz : (∑ i, reduce n X (g i)) = 0)
    (keep : ∀ (p : ℕ) [Fact p.Prime], p ∣ n → ∀ r : Row ι,
      Short.affine (fun i j => (X i j : ℚ)) r → Short.affine (reduce p X) r)
    (k : ℕ) (hk : k ∣ n) (r : Row ι) (hr : Short.affine (fun i j => (X i j : ℚ)) r) :
    (k:ℤ) ∣ ∑ i, r (g i) := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    by_cases e : k = 1
    · simp [e]
    obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd e
    have lt := Nat.div_lt_self (Nat.pos_of_dvd_of_pos hk hn) pr.one_lt
    have eq := Nat.mul_div_cancel' hp
    have dn : (k / p) ∣ n := dvd_trans ⟨p,by rw [mul_comm,eq]⟩ hk
    letI : Fact p.Prime := ⟨pr⟩
    obtain ⟨c,u,s,hs,h⟩ := digit X r hr (keep p (hp.trans hk) r hr)
    have ds := ih (k / p) lt dn s hs
    have dx (j) : (n:ℤ) ∣ ∑ i, X (g i) j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [reduce,Int.cast_sum,sum_apply,Pi.zero_apply] using congrFun hz j
    simp only [h,sum_add_distrib,← mul_sum]
    apply dvd_add
    · apply dvd_trans (show (k:ℤ) ∣ (n:ℤ) by exact_mod_cast hk)
      apply dvd_add
      · simp
      · rw [sum_comm]
        apply dvd_sum
        intro j _
        rw [← mul_sum]
        exact dvd_mul_of_dvd_right (dx j) _
    · have db := mul_dvd_mul_left (p:ℤ) ds
      rwa [← Nat.cast_mul,eq] at db

theorem good_axes {X : Configuration ι d} (hX : UnitConfig X)
    (b : Fin d → ℕ) (hb : ∀ j, 1 ≤ b j) (hc : ∀ i j, (X i j).natAbs ≤ b j)
    (hn : 0 < n) (rough : ∀ p : ℕ, p.Prime → p ∣ n → (d+1).factorial * (∏ j, b j) < p) :
    Hollow n (reduce n X) := by
  apply lift_test hn hX
  intro S g r hz ha
  apply lift_sum hn (fun i : ↥S => X i.val) g hz _ n dvd_rfl r ha
  intro p pr hd
  exact Short.affine_reduce_axes _ b hb (fun i => hc i.val) (rough p pr.out hd)

theorem axes {a b : ℕ} {X : Configuration ι (d+1)}
    (h₀ : ∀ i, (X i 0).natAbs ≤ 2^a) (h₁ : ∀ i (j : Fin d), (X i j.succ).natAbs ≤ 2^b)
    (hx : UnitConfig X) (hd : d ≤ 4) (hn : 0 < n)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n → 2^(10 + (a+b*d)) < p) :
    Hollow n (reduce n X) := by
  let heights : Fin (d+1) → ℕ := Fin.cons (2^a) (fun _ => 2^b)
  apply good_axes hx heights
  · intro j
    cases j using Fin.cases with
    | zero => exact Nat.one_le_pow a _ (by decide : 0 < 2)
    | succ j => exact Nat.one_le_pow b _ (by decide : 0 < 2)
  · intro i j
    cases j using Fin.cases with
    | zero => exact h₀ i
    | succ j => exact h₁ i j
  · exact hn
  · intro p pr hv
    apply lt_of_le_of_lt _ (hp p pr hv)
    rw [Fin.prod_univ_succ]
    change (d+1+1).factorial * (2^a * ∏ _ : Fin d, (2:ℕ)^b) ≤ _
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,← pow_add]
    have hc : (d+1+1).factorial ≤ 2^10 :=
      (Nat.factorial_le (show d+1+1 ≤ 6 by omega)).trans (by decide)
    rw [pow_add 2 10]
    exact Nat.mul_le_mul_right _ hc

theorem small_reduce {X : Configuration ι (d+1)} (hs : Last.small X) (hX : UnitConfig X)
    (hd : d ≤ 4) (hn : Large n) : Hollow n (reduce n X) :=
  axes (a:=1005280) (b:=894) hs.1 hs.2 hX hd (lt_trans Nat.zero_lt_one hn.1)
    (fun p pr hv => (Last.power (by omega)).trans_lt (hn.2 p pr hv))

assert_kernel_only axes
assert_kernel_only lift_sum
assert_kernel_only good_axes
assert_kernel_only small_reduce
#print axioms Zakharov.Link.good_axes
end Zakharov.Link
