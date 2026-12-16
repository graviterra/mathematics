import TetraStereo.Combinatorics.ShortLinkMass

/-!
# Eventual divisibility for additive sets of lengths

The least positive gap between positive lengths divides every length.
The two lengths realizing that gap are therefore consecutive multiples
of it. Their nonnegative sums supply all sufficiently large multiples.
Neither a zero length nor a finite generating list is assumed.
-/

namespace Zakharov.Link

variable {S : ℕ → Prop}

private theorem add_copies (h : ∀ a b, S a → S b → S (a+b))
    {a b : ℕ} (ha : S a) (hb : S b) (k : ℕ) : S (a + k*b) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc]
    exact h _ _ ih hb

/-- For a pair of consecutive positive multiples of d, it suffices to
start at d times the square of the smaller quotient. -/
theorem consecutive (h : ∀ a b, S a → S b → S (a+b))
    {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (ha : S (d*k)) (hb : S (d*k+d))
    {n : ℕ} (hn : d * (k*k) ≤ n) (hdiv : d ∣ n) : S n := by
  obtain ⟨q,rfl⟩ := hdiv
  have hq := Nat.le_of_mul_le_mul_left hn hd
  have lt : q % k < q / k :=
    (Nat.mod_lt q hk).trans_le ((Nat.le_div_iff_mul_le hk).mpr hq)
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show q % k + 1 ≤ q / k from lt)
  have eq : d*q = (d*k + l*(d*k)) + q%k*(d*k + d) := by
    calc
      _ = d * (q % k + k * (q / k)) := congrArg (d * ·) (Nat.mod_add_div q k).symm
      _ = _ := by rw [hl]; ring
  rw [eq]
  exact add_copies h (add_copies h ha ha l) hb _

theorem period (S : ℕ → Prop) (h : ∀ a b, S a → S b → S (a+b)) :
    ∃ m d : ℕ, ∀ n ≥ m, S n ↔ d ∣ n := by
  classical
  by_cases pos : ∃ a : ℕ, 0 < a ∧ S a
  · obtain ⟨a,ha,hsa⟩ := pos
    have gap : ∃ d : ℕ, 0 < d ∧ ∃ b : ℕ, 0 < b ∧ S b ∧ S (b+d) :=
      ⟨a,ha,a,ha,hsa,h _ _ hsa hsa⟩
    let d := Nat.find gap
    obtain ⟨hd,b,hb,hs,hs'⟩ := Nat.find_spec gap
    have divides (n : ℕ) (hn : S n) : d ∣ n := by
      apply Nat.dvd_of_mod_eq_zero
      by_contra ne
      let q := n / d
      have eq : b + q*(b+d) + n%d = (b+n) + q*b := by
        have he : n % d + q*d = n := by rw [mul_comm q]; exact Nat.mod_add_div n d
        rw [mul_add]
        omega
      have ge : d ≤ n % d := Nat.find_min' gap
        ⟨Nat.pos_of_ne_zero ne, b + q*(b+d), Nat.add_pos_left hb _,
          add_copies h hs hs' q, eq.symm ▸ add_copies h (h _ _ hs hn) hs q⟩
      exact (Nat.mod_lt n hd).not_ge ge
    obtain ⟨k,hk⟩ := divides b hs
    have pk : 0 < k := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hk; omega)
    rw [hk] at hs hs'
    exact ⟨d*(k*k),d,fun n hn => ⟨divides n,consecutive h hd pk hs hs' hn⟩⟩
  · refine ⟨1,0,fun n hn => ⟨fun hs => (pos ⟨n,hn,hs⟩).elim,fun he => ?_⟩⟩
    rw [zero_dvd_iff] at he
    omega

assert_kernel_only consecutive
assert_kernel_only period
#print axioms Zakharov.Link.period

end Zakharov.Link
