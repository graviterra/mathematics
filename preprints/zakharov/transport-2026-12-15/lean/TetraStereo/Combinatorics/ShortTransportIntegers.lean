import TetraStereo.Combinatorics.ShortTransportPair

/-!
# Starting the transport with bounded integers

The common integer representatives at each depth are bounded by
squaring the preceding height. Below the characteristic threshold,
vanishing in the source forces the integer representative to be zero.
-/
namespace Zakharov.Transport

def height (t : ℕ) : ℕ := 2^(2685 * 2^t)

theorem height_mono : Monotone height := by
  intro s t h
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

theorem height_succ (s : ℕ) : height (s+1) = height s * height s := by
  unfold height
  rw [pow_succ 2 s,← Nat.mul_assoc,pow_mul,sq]

private theorem two_le_height (s : ℕ) : 2 ≤ height s := by
  have e : 0 < 2685 * 2^s := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  exact (pow_one (2 : ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) e)

private theorem height_add {s a b : ℕ} (ha : a ≤ height s) (hb : b ≤ height s) :
    a + b ≤ height (s+1) := by
  rw [height_succ]
  apply (Nat.add_le_add ha hb).trans
  rw [← mul_two]
  exact Nat.mul_le_mul_left _ (two_le_height s)

def sameIntegers (K L : Type) [Field K] [Field L] : Chain K L where
  rel s a b := ∃ z : ℤ, z.natAbs ≤ height s ∧ (z : K) = a ∧ (z : L) = b
  zero _ := ⟨0,Nat.zero_le _,Int.cast_zero,Int.cast_zero⟩
  one s := ⟨1,(show 1 ≤ 2 by decide).trans (two_le_height s),Int.cast_one,Int.cast_one⟩
  mono := by
    rintro s t a b h ⟨z,hz,u,v⟩
    exact ⟨z,hz.trans (height_mono h),u,v⟩
  add := by
    rintro s a b c d ⟨u,hu,rfl,rfl⟩ ⟨v,hv,rfl,rfl⟩
    exact ⟨u+v,(Int.natAbs_add_le _ _).trans (height_add hu hv),Int.cast_add _ _,Int.cast_add _ _⟩
  sub := by
    rintro s a b c d ⟨u,hu,rfl,rfl⟩ ⟨v,hv,rfl,rfl⟩
    refine ⟨u-v,?_,Int.cast_sub _ _,Int.cast_sub _ _⟩
    rw [sub_eq_add_neg]
    exact (Int.natAbs_add_le _ _).trans (height_add hu (by simpa using hv))
  mul := by
    rintro s a b c d ⟨u,hu,rfl,rfl⟩ ⟨v,hv,rfl,rfl⟩
    refine ⟨u*v,?_,Int.cast_mul _ _,Int.cast_mul _ _⟩
    rw [Int.natAbs_mul,height_succ]
    exact Nat.mul_le_mul hu hv

theorem integer_chain (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [CharZero L]
    (t : ℕ) (hp : height t < p) :
    ∃ R : Chain (ZMod p) L, R.Sound t ∧
      ∀ z : ℤ, z.natAbs ≤ 2^2685 → R.rel 0 (z : ZMod p) (z : L) := by
  refine ⟨sameIntegers (ZMod p) L,?_,?_⟩
  · rintro a b ⟨z,hz,rfl,rfl⟩
    rw [Int.cast_eq_zero (α := L)]
    constructor
    · intro h
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h) (by simpa using hz.trans_lt hp)
    · rintro rfl
      exact Int.cast_zero
  · intro z hz
    exact ⟨z,by simpa only [height,pow_zero,mul_one] using hz,rfl,rfl⟩

assert_kernel_only integer_chain
#print axioms Zakharov.Transport.integer_chain
end Zakharov.Transport
