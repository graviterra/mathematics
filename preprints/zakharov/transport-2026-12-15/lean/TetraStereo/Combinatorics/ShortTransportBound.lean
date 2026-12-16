import TetraStereo.Combinatorics.ShortTransportNormal

/-!
# A numerical exclusion of upward exceptions in dimension five

Only the first unattained lattice size matters. The normalized size
test at that size has no witness in any sufficiently large prime field.
A single large prime divisor then suffices for the weak upper bound.
-/
namespace Zakharov.Transport
open Short EmptySimplexPacking
variable {m n p k : ℕ}

def threshold (k : ℕ) : ℕ := max (2^1048576) (height (depth k))
def cutoff : ℕ := threshold 135

theorem step_eq (t : ℕ) : step t = 5 * (2^t)^2 + 7 * 2^t + 3 := by
  unfold step reserve
  ring

theorem parts (hp : threshold k < p) : 2^1048576 < p ∧ height (depth k) < p :=
  max_lt_iff.mp hp

def Covers (k : ℕ) : Prop := ∀ m, Link.base < m → m ≤ 53 → Normal m k

theorem cover_135 : Covers 135 := fun _ lb hi => normal_135 lb hi

theorem Covers.upper (a : Covers k) (pr : p.Prime) (hp : threshold k < p) :
    weak p 5 ≤ L 5 := by
  letI : Fact p.Prime := ⟨pr⟩
  obtain ⟨h0,ht⟩ := parts hp
  by_contra! h
  have hi := (Last.up_gap h0 h).2.2.1
  have lb : Link.base < weak p 5 := lt_of_le_of_lt (max_le edel (dimension_step 4)) h
  have lo := edel.trans h.le
  exact h.not_ge ((a _ lb hi).upper ht h0 le_rfl (by omega) (by omega) le_rfl)

theorem upper (pr : p.Prime) (hp : cutoff < p) : weak p 5 ≤ L 5 :=
  cover_135.upper pr hp

theorem one_factor (hn : 0 < n) (pr : p.Prime) (hd : p ∣ n) (hp : cutoff < p) :
    weak n 5 ≤ L 5 := (Link.weak_divisor hn pr hd).trans (upper pr hp)

theorem odd_if_42 (h : L 5 = 42) (hn : 1 < n) (ho : Odd n)
    (pr : p.Prime) (hd : p ∣ n) (hp : cutoff < p) : weak n 5 = 42 :=
  le_antisymm ((one_factor (Nat.zero_lt_of_lt hn) pr hd hp).trans h.le)
    ((Link.five_odd hn).mpr ho)

theorem exact_of_height {H : ℕ} {X : Configuration (Fin (L 5)) 5}
    (hX : UnitConfig X) (hH : 1 ≤ H) (hc : ∀ i j, (X i j).natAbs ≤ H)
    (hn : 1 < n) (hp : ∀ q : ℕ, q.Prime → q ∣ n → max cutoff (720*H^5) < q) :
    Hollow n (reduce n X) ∧ weak n 5 = L 5 := by
  have pos := Nat.zero_lt_of_lt hn
  obtain ⟨q,pr,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have ok : Hollow n (reduce n X) := by
    apply Link.good_axes hX (fun _ => H) (fun _ => hH) hc pos
    intro t ht hd
    simpa [show (5+1).factorial = 720 by decide] using (max_lt_iff.mp (hp t ht hd)).2
  exact ⟨ok,le_antisymm (one_factor pos pr hd (max_lt_iff.mp (hp q pr hd)).1)
    (Link.weak_lower pos pr hd ⟨_,ok⟩)⟩

theorem remaining (hn : Link.Large n) (pr : p.Prime) (hd : p ∣ n) (hp : cutoff < p)
    (h : weak n 5 ≠ L 5) :
    weak n 5 < L 5 ∧ Link.Possible (L 5) := by
  have lt := lt_of_le_of_ne (one_factor (Nat.zero_lt_of_lt hn.1) pr hd hp) h
  exact ⟨lt,Link.discrepancy (.inl rfl) (.inr ⟨n,hn,rfl⟩) lt le_rfl⟩

assert_kernel_only step_eq
assert_kernel_only cover_135
assert_kernel_only Covers.upper
assert_kernel_only upper
assert_kernel_only one_factor
assert_kernel_only odd_if_42
assert_kernel_only exact_of_height
assert_kernel_only remaining
#print axioms Zakharov.Transport.upper
#print axioms Zakharov.Transport.one_factor
#print axioms Zakharov.Transport.exact_of_height
end Zakharov.Transport
