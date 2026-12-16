import TetraStereo.Combinatorics.ShortLinkDivisor

/-!
# The exact weak maximum at every positive even length

The binary cube works at every modulus. At even lengths, reduction to
two forces the same bound from above. In dimension five the resulting
32 labels are separated from the 42-label example at every odd length
greater than one.
-/

namespace Zakharov.Link
open EmptySimplexPacking

variable {n d : ℕ}

/-- Form the cube as a product of two-point sets. -/
theorem cube (n d : ℕ) : 2^d ∈ wSizes n d := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact ⟨0,fun _ _ _ _ => Subsingleton.elim _ _⟩
  | succ d ih =>
    rw [pow_succ]
    exact product_sizes ih (binary_size n)

theorem weak_even (hn : 0 < n) (he : Even n) : weak n d = 2^d := by
  have hd : 2 ∣ n := by
    obtain ⟨k,hk⟩ := he
    exact ⟨k,hk.trans (two_mul k).symm⟩
  refine le_antisymm ((weak_divisor hn Nat.prime_two hd).trans ?_)
    (weak_lower hn Nat.prime_two hd (cube n d))
  obtain ⟨v,hv⟩ := weakAttained Nat.prime_two d
  have inj := hollow_injective (show 2 ≤ 2 from le_rfl)
    (fun a : Fin d → ZMod 2 => by
      funext k
      rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]) hv
  simpa only [Fintype.card_fin, Fintype.card_fun, ZMod.card] using
    Fintype.card_le_of_injective v inj

theorem five_odd (hn : 1 < n) : 42 ≤ weak n 5 ↔ Odd n := by
  constructor
  · intro h
    rcases Nat.even_or_odd n with he|ho
    · rw [weak_even (by omega) he] at h
      exact absurd h (by decide)
    · exact ho
  · rintro ⟨k,hk⟩
    obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    exact weak_lower (by omega) pr hp (Edel.Modular.labels (by omega))

assert_kernel_only cube
assert_kernel_only weak_even
assert_kernel_only five_odd
#print axioms Zakharov.Link.weak_even
#print axioms Zakharov.Link.five_odd
end Zakharov.Link
