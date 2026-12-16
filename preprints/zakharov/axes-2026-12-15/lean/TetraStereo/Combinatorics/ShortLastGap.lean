import TetraStereo.Combinatorics.ShortLastWindow
import TetraStereo.Combinatorics.SmallSpatialSharp

/-! # The finite window for the prime comparison in dimension five

The effective bound applies to comparisons at every size, independently
of the value of either maximum. It makes no use of the qualitative
stabilization theorem in dimension five.
-/
namespace Zakharov.Last
open Short EmptySimplexPacking
variable {n t p : ℕ}

theorem Profile.bound (h : Profile n t) (hd : 2 * L 4 < n) (hn : 42 < n) : n ≤ 53 := by
  rcases h with ⟨_,h⟩|⟨_,h|⟨_,_,hg,hc⟩⟩
  · omega
  · omega
  · exact spatial_sharp hg hc hd hn

/-- The two maxima either agree or both lie inside an explicit interval.
The interval tightens when more information about L(4) becomes available. -/
def discrepancy (x y : ℕ) : Prop :=
  max 42 (2 * L 4) ≤ x ∧ x < y ∧ y ≤ 53 ∧ 3*y ≤ 62 + 4*L 4

theorem discrepancy.gap {x y : ℕ} (h : discrepancy x y) :
    20 ≤ L 4 ∧ L 4 ≤ 26 ∧ y ≤ x + 6 := by
  have lo := twenty
  unfold discrepancy at h
  omega

theorem discrepancy.of_narrow {K : Type} [Field K] {X : Fin n → Fin 5 → K}
    (h : Narrow X) {m : ℕ} (lo : max 42 (2 * L 4) ≤ m) (lt : m < n) :
    discrepancy m n := by
  obtain ⟨t,ht⟩ := h.profile
  have hd : 2 * L 4 < n := by omega
  have hn : 42 < n := by omega
  exact ⟨lo,lt,ht.bound hd hn,(ht.window hd hn).2.1⟩

variable [Fact p.Prime]

theorem up_gap (hp : 2^1048576 < p) (h : L 5 < weak p 5) :
    discrepancy (L 5) (weak p 5) := by
  obtain ⟨_,hX⟩ := weakAttained (Fact.out : p.Prime) 5
  letI : Nontrivial (Fin (weak p 5)) :=
    Fin.nontrivial_iff_two_le.mpr ((show 2 ≤ 42 by decide).trans (edel.trans h.le))
  exact discrepancy.of_narrow (up hp h hX) (max_le edel (dimension_step 4)) h

theorem down_gap (hp : 2^1048576 < p) (h : weak p 5 < L 5) :
    discrepancy (weak p 5) (L 5) := by
  obtain ⟨_,hX⟩ := lAttained 5
  letI : Nontrivial (Fin (L 5)) := Fin.nontrivial_iff_two_le.mpr ((show 2 ≤ 42 by decide).trans edel)
  exact discrepancy.of_narrow (down hp h hX) (five_lower hp) h

theorem window (hp : 2^1048576 < p) (h : weak p 5 ≠ L 5) :
    discrepancy (min (L 5) (weak p 5)) (max (L 5) (weak p 5)) := by
  rcases lt_or_gt_of_ne h with lt|lt
  · rw [min_eq_right lt.le,max_eq_left lt.le]
    exact down_gap hp lt
  · rw [min_eq_left lt.le,max_eq_right lt.le]
    exact up_gap hp lt

theorem distance (hp : 2^1048576 < p) : weak p 5 ≤ L 5 + 6 ∧ L 5 ≤ weak p 5 + 6 := by
  by_cases h : weak p 5 = L 5
  · simp [h]
  have hg := (window hp h).gap.2.2
  omega

theorem tail (hp : 2^1048576 < p) : max 53 (weak p 5) = max 53 (L 5) := by
  by_cases h : weak p 5 = L 5
  · rw [h]
  have hi := (window hp h).2.2.1
  omega

theorem large_equality (hp : 2^1048576 < p)
    (h : 27 ≤ L 4 ∨ 54 ≤ L 5 ∨ 54 ≤ weak p 5) : weak p 5 = L 5 := by
  by_contra ne
  have hw := window hp ne
  have h4 := hw.gap.2.1
  have hi := hw.2.2.1
  omega

/-- The numerical cutoff alone suffices for the size test outside 43 through 53. -/
theorem outside (hp : 2^1048576 < p) (hn : n ≤ 42 ∨ 54 ≤ n) :
    n ∈ wSizes p 5 ↔ n ∈ lSizes 5 := by
  rw [wSizes_iff Fact.out,lSizes_iff]
  have lo := five_lower hp
  have ll := edel
  have eq := tail hp
  omega

assert_kernel_only window
assert_kernel_only distance
assert_kernel_only tail
assert_kernel_only large_equality
assert_kernel_only outside
#print axioms Zakharov.Last.window
#print axioms Zakharov.Last.distance
#print axioms Zakharov.Last.outside
end Zakharov.Last
