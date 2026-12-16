import TetraStereo.Combinatorics.UniversalRecoverTraffic
import TetraStereo.Combinatorics.UniversalRecoverDefect
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Summing cyclic discrepancies over shifts with the same gcd

Every shift in a band generates the same subgroup of the ring. A bounded
change of the word can change the mismatch count at each shift, but under
the repetition bound the same threshold works for their average.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic
open Finset Function

variable {n : ℕ} [NeZero n]

def band (w : ZMod n → Bool) (r : ℕ) : ℕ :=
  ∑ k : ZMod n, if n.gcd k.val = r then Defect.mismatch w k else 0

theorem split_band (w : ZMod n → Bool) {g : ℕ} (gn : g ∣ n) :
    (∑ k : ZMod n, if g ∣ k.val then Defect.mismatch w k else 0) =
      band w g + ∑ r ∈ (range (n+1)).filter (fun r => g ∣ r ∧ r ∣ n ∧ g < r), band w r := by
  let S := (range (n+1)).filter fun r => g ∣ r ∧ r ∣ n ∧ g < r
  have each (k : ZMod n) :
      (if g ∣ k.val then Defect.mismatch w k else 0) =
      (if n.gcd k.val = g then Defect.mismatch w k else 0) +
        ∑ r ∈ S, if n.gcd k.val = r then Defect.mismatch w k else 0 := by
    rw [sum_ite_eq]
    have dn := Nat.gcd_dvd_left n k.val
    have lt : n.gcd k.val < n+1 := Nat.lt_succ_of_le (Nat.le_of_dvd (NeZero.pos n) dn)
    have iff : g ∣ n.gcd k.val ↔ g ∣ k.val :=
      ⟨fun h => h.trans (Nat.gcd_dvd_right _ _),Nat.dvd_gcd gn⟩
    simp only [S,mem_filter,mem_range,lt,dn,iff,true_and]
    by_cases h : g ∣ k.val
    · have le := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos dn (NeZero.pos n)) (iff.mpr h)
      rcases le.eq_or_lt with eq|b
      · simp [h,eq.symm]
      simp [h,b,b.ne']
    have ne : n.gcd k.val ≠ g := fun eq => h (iff.mp (eq ▸ dvd_rfl))
    simp [h,ne]
  simp_rw [each]
  rw [sum_add_distrib]
  exact congrArg (band w g + ·) (sum_comm)

theorem band_period (w : ZMod n → Bool) (k : ZMod n) :
    Periodic w k ↔ Periodic w (n.gcd k.val : ZMod n) := by
  constructor
  · intro h
    exact Defect.common_period (by simp [Periodic])
      (by rwa [ZMod.natCast_zmod_val])
  intro h
  obtain ⟨d,eq⟩ := Nat.gcd_dvd_right n k.val
  have e : k = (d : ZMod n) * (n.gcd k.val : ZMod n) := by
    rw [mul_comm,← Nat.cast_mul,← eq,ZMod.natCast_zmod_val]
  rw [e]
  exact h.nat_mul d

theorem band_test {w v : ZMod n → Bool} {E : Finset (ZMod n)} {p e g : ℕ}
    (hd : p ∣ n) (a : Periodic w (p : ZMod n))
    (h : ∀ i, i ∉ E → w i = v i) (size : E.card ≤ e) (small : 2*e < n/p) (gn : g ∣ n) :
    band v g ≤ 2*e*(univ.filter (fun k : ZMod n => n.gcd k.val = g)).card ↔
      Periodic w (g : ZMod n) := by
  let S := univ.filter fun k : ZMod n => n.gcd k.val = g
  have ne : S.Nonempty := by
    refine ⟨(g : ZMod n),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [ZMod.val_natCast,Nat.gcd_comm n,← Nat.gcd_rec]
    exact Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd gn dvd_rfl)
  have iff (k : ZMod n) (hk : k ∈ S) :
      Defect.mismatch v k ≤ 2*e ↔ Periodic w (g : ZMod n) := by
    rw [Defect.recover hd a E h size small,band_period w k,(mem_filter.mp hk).2]
  have eq : 2*e*S.card = ∑ _ ∈ S, 2*e := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
  rw [band,← sum_filter,eq]
  constructor
  · intro le
    by_contra bad
    exact le.not_gt (sum_lt_sum_of_nonempty ne (fun k hk =>
      Nat.lt_of_not_ge (fun l => bad ((iff k hk).mp l))))
  exact fun good => sum_le_sum fun k hk => (iff k hk).mpr good

assert_kernel_only split_band
assert_kernel_only band_period
assert_kernel_only band_test
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
