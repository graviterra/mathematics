import TetraStereo.Combinatorics.ShortLinkEven
import TetraStereo.Combinatorics.ShortLinkHeight

/-!
# Large prime factors give exact maxima through dimension four

A prime divisor supplies the upper bound. For the lower bound use the
cube, the nine-point witness and a bounded four-dimensional maximizer.
The last witness also doubles to give a five-dimensional lower bound.
-/
namespace Zakharov.Link
variable {n : ℕ}

private theorem odd_length (hn : Large n) : Odd n := by
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨k,hk⟩ := he
    have h := hn.2 2 Nat.prime_two ⟨k,hk.trans (two_mul k).symm⟩
    exact absurd (Last.large h) (by decide)
  · exact ho

private theorem four_labels (hn : Large n) : L 4 ∈ wSizes n 4 := by
  obtain ⟨X,hs,hX⟩ := Last.four_model
  exact ⟨_,small_reduce (d:=3) hs hX (by decide) hn⟩

theorem through_four (hn : Large n) (d : ℕ) (hd : d ≤ 4) : weak n d = L d := by
  obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd hn.1.ne'
  have pos := Nat.zero_lt_of_lt hn.1
  refine le_antisymm ((weak_divisor pos pr hp).trans (Last.through_four pr (hn.2 p pr hp) d hd).le)
    (weak_lower pos pr hp ?_)
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · rw [L_zero]
    exact cube n 0
  · rw [L_one]
    exact cube n 1
  · rw [L_two]
    exact cube n 2
  · rw [three_exact]
    obtain ⟨k,hk⟩ := odd_length hn
    exact NineSlice.labels (by omega)
  · exact four_labels hn

theorem five_lower (hn : Large n) : max 42 (2 * L 4) ≤ weak n 5 := by
  obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd hn.1.ne'
  exact max_le ((five_odd hn.1).mpr (odd_length hn))
    (weak_lower (Nat.zero_lt_of_lt hn.1) pr hp (product_sizes (binary_size n) (four_labels hn)))

assert_kernel_only through_four
assert_kernel_only five_lower
#print axioms Zakharov.Link.through_four
#print axioms Zakharov.Link.five_lower
end Zakharov.Link
