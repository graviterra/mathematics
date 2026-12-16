import TetraStereo.Combinatorics.ShortLinkMean

/-!
# Divisor monotonicity for positive lengths

Repeating a nonconstant list preserves its integral mean. Consequently
a configuration hollow at length n remains hollow at every divisor.
A prime divisor also supplies the finite upper bound needed to interpret
the supremum at a composite length.
-/

namespace Zakharov.Link
open EmptySimplexPacking

variable {p n r d : ℕ}

theorem Bad.multiple {A : Configuration (Fin r) d} {y : Mean A}
    (h : Bad A y p) (hn : 0 < n) (hd : p ∣ n) : Bad A y n := by
  obtain ⟨k,rfl⟩ := hd
  cases k with
  | zero => simp at hn
  | succ k =>
    clear hn
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Nat.mul_succ]
      exact add_bad A y _ _ ih h

theorem hollow_divisor (hn : 0 < n) (hd : p ∣ n) (A : Configuration (Fin r) d)
    (h : Hollow n (reduce n A)) : Hollow p (reduce p A) := by
  by_contra bad
  obtain ⟨y,hy⟩ := (bad_iff A p).mp bad
  exact (bad_iff A n).mpr ⟨y,hy.multiple hn hd⟩ h

theorem size_divisor (hn : 0 < n) (hd : p ∣ n) (h : r ∈ wSizes n d) :
    r ∈ wSizes p d := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨X,hX⟩ := h
  let A : Configuration (Fin r) d := fun i j => ((X i j).val : ℤ)
  have he : reduce n A = X := by
    funext i j
    simp only [reduce,A,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact ⟨reduce p A,hollow_divisor hn hd A (he.symm ▸ hX)⟩

theorem weak_divisor (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    weak n d ≤ weak p d := by
  have ne : (wSizes n d).Nonempty :=
    ⟨1,0,fun _ _ _ _ => Subsingleton.elim _ _⟩
  exact csSup_le ne (fun _ h => (Short.wSizes_iff hp).mp (size_divisor hn hd h))

theorem weak_lower (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) (h : r ∈ wSizes n d) :
    r ≤ weak n d :=
  le_csSup ((wBounded hp d).mono (fun _ g => size_divisor hn hd g)) h

assert_kernel_only Bad.multiple
assert_kernel_only hollow_divisor
assert_kernel_only size_divisor
assert_kernel_only weak_divisor
assert_kernel_only weak_lower
#print axioms Zakharov.Link.weak_divisor
end Zakharov.Link
