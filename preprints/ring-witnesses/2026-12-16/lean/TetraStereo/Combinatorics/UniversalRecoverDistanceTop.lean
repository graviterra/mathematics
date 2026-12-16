import TetraStereo.Combinatorics.UniversalRecoverDistance

/-!
# Only the two largest distinct prime divisors control worst-case period ambiguity

The reduced comparison is componentwise monotone in the two candidate
prime periods. This also handles even rings and all ties at period two.
-/

namespace TetraStereo.Combinatorics.Universal.Recover

variable {n p q r s : ℕ}

theorem gap_swap (n p q : ℕ) : gap n p q = gap n q p := by
  rw [gap,gap,Nat.add_comm p q,Nat.mul_comm p q]

theorem gap_scale (m : p*q ∣ n) : gap n p q * (p*q) = n*(p+q-2) := by
  rw [gap,Nat.mul_right_comm,Nat.div_mul_cancel m]

private theorem cross (pr : p ≤ r) (hq : 2 ≤ q) : (r+q-2)*p ≤ (p+q-2)*r := by
  rw [Nat.add_sub_assoc hq,Nat.add_sub_assoc hq,Nat.add_mul,Nat.add_mul,Nat.mul_comm r p]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ pr) _

theorem gap_anti (hp : 2 ≤ p) (hq : 2 ≤ q) (pr : p ≤ r) (qs : q ≤ s)
    (pq : p*q ∣ n) (rs : r*s ∣ n) : gap n r s ≤ gap n p q := by
  have first := Nat.mul_le_mul_right q (cross pr (hq.trans qs))
  have next := Nat.mul_le_mul_right r (cross qs hp)
  rw [Nat.add_comm s p,Nat.add_comm q p,Nat.mul_right_comm,Nat.mul_right_comm (p+q-2)] at next
  have e := Nat.mul_le_mul_left n (first.trans next)
  have h : 0 < (p*q)*(r*s) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
    (Nat.mul_pos (by omega) (by omega))
  refine Nat.le_of_mul_le_mul_right ?_ h
  rw [Nat.mul_comm (p*q) (r*s),← Nat.mul_assoc,gap_scale rs,
    Nat.mul_comm (r*s) (p*q),← Nat.mul_assoc (gap n p q),gap_scale pq]
  simpa only [Nat.mul_assoc] using e

/-- p is the second largest prime factor and q the largest. -/
structure TopPair (n p q : ℕ) : Prop where
  lp : p.Prime
  rp : q.Prime
  ln : p ∣ n
  rn : q ∣ n
  lt : p < q
  maximal : ∀ r : ℕ, r.Prime → r ∣ n → r ≠ q → r ≤ p

theorem TopPair.upper (top : TopPair n p q) (pr : r.Prime) (rn : r ∣ n) : r ≤ q := by
  by_cases h : r = q
  · exact h.le
  exact (top.maximal r pr rn h).trans top.lt.le

theorem TopPair.lower (top : TopPair n p q)
    (hr : r.Prime) (hs : s.Prime) (rn : r ∣ n) (sn : s ∣ n) (ne : r ≠ s) :
    gap n p q ≤ gap n r s := by
  have pq := ((Nat.coprime_primes top.lp top.rp).mpr top.lt.ne).mul_dvd_of_dvd_of_dvd top.ln top.rn
  have rs := ((Nat.coprime_primes hr hs).mpr ne).mul_dvd_of_dvd_of_dvd rn sn
  by_cases a : r = q
  · rw [gap_swap n r s]
    exact gap_anti hs.two_le hr.two_le (top.maximal s hs sn (a ▸ ne.symm)) a.le
      (by rwa [Nat.mul_comm]) pq
  exact gap_anti hr.two_le hs.two_le (top.maximal _ hr rn a) (top.upper hs sn) rs pq

theorem TopPair.ambiguity (top : TopPair n p q) (e f : ℕ) :
    Ambiguous n e f ↔ gap n p q ≤ e+f := by
  rw [ambiguous_iff]
  constructor
  · rintro ⟨r,s,ne,hr,hs,rn,sn,b⟩
    exact (top.lower hr hs rn sn ne).trans b
  exact fun h => ⟨p,q,top.lt.ne,top.lp,top.rp,top.ln,top.rn,h⟩

theorem top_210 : TopPair 210 5 7 where
  lp := by decide
  rp := by decide
  ln := by decide
  rn := by decide
  lt := by decide
  maximal := by
    intro r pr rn ne
    have h := prime_210 pr rn
    simp at h
    omega

assert_kernel_only gap_swap
assert_kernel_only gap_scale
assert_kernel_only gap_anti
assert_kernel_only TopPair.upper
assert_kernel_only TopPair.lower
assert_kernel_only TopPair.ambiguity
assert_kernel_only top_210
end TetraStereo.Combinatorics.Universal.Recover
