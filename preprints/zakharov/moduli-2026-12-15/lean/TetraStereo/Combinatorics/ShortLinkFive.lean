import TetraStereo.Combinatorics.ShortLinkCommon
import TetraStereo.Combinatorics.ShortLinkDelete

/-!
# At most five size tests once the four-dimensional maximum is fixed

Compare the lattice maximum and all weak maxima with sufficiently
large prime factors simultaneously. Two such answers differ by at
most five, even if neither is the lattice answer.
-/
namespace Zakharov.Link
open Short EmptySimplexPacking
variable {n m x y : ℕ}

def Answer (x : ℕ) := x = L 5 ∨ ∃ n, Large n ∧ x = weak n 5

theorem large_factor (hn : Large n) : ∃ p, p.Prime ∧ p ∣ n ∧ 2^1048576 < p := by
  obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd (ne_of_gt hn.1)
  exact ⟨p,pr,hp,hn.2 p pr hp⟩

theorem Answer.lower (h : Answer x) : base ≤ x := by
  rcases h with rfl|⟨n,hn,rfl⟩
  · exact max_le edel (dimension_step 4)
  · exact five_lower hn

theorem Answer.realize (h : Answer x) (lb : base < m) (out : ¬ Possible m)
    (le : m ≤ x) : Common m := by
  rcases h with rfl|⟨n,hn,rfl⟩
  · exact common_lattice lb out (lSizes_iff.mpr le)
  obtain ⟨p,pr,hp,hi⟩ := large_factor hn
  letI : Fact p.Prime := ⟨pr⟩
  exact common_prime hi lb out ((wSizes_iff pr).mpr
    (le.trans (weak_divisor (lt_trans Nat.zero_lt_one hn.1) pr hp)))

theorem Common.le (h : Common m) (hy : Answer y) : m ≤ y := by
  obtain ⟨X,hX,h⟩ := h
  rcases hy with rfl|⟨n,hn,rfl⟩
  · exact lSizes_iff.mp ⟨X,hX⟩
  obtain ⟨p,pr,hp,_⟩ := large_factor hn
  exact weak_lower (lt_trans Nat.zero_lt_one hn.1) pr hp ⟨_,h n hn⟩

theorem discrepancy (hx : Answer x) (hy : Answer y) (lo : y < m) (hi : m ≤ x) :
    Possible m := by
  by_contra out
  exact lo.not_ge ((hx.realize (hy.lower.trans_lt lo) out hi).le hy)

theorem five_tests (hx : Answer x) (hy : Answer y) :
    x = y ↔ ∀ m : ℕ, Possible m → (m ≤ x ↔ m ≤ y) := by
  refine ⟨fun eq _ _ => by rw [eq],fun h => ?_⟩
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (lt.not_ge ((h y (discrepancy hy hx lt le_rfl)).mpr le_rfl)).elim
  · exact eq
  · exact (gt.not_ge ((h x (discrepancy hx hy gt le_rfl)).mp le_rfl)).elim

theorem distance (hx : Answer x) (hy : Answer y) : x ≤ y + 5 := by
  by_contra! h
  have hi := (discrepancy hx hy (by omega : y < x) le_rfl).2.1
  have lo := hy.lower
  omega

theorem distance_five (hn : Large n) :
    weak n 5 ≤ L 5 + 5 ∧ L 5 ≤ weak n 5 + 5 := by
  have hw : Answer (weak n 5) := .inr ⟨n,hn,rfl⟩
  have hl : Answer (L 5) := .inl rfl
  exact ⟨distance hw hl,distance hl hw⟩

theorem same_above (hx : Answer x) (hy : Answer y)
    (h : base + 5 < x ∨ 53 < x ∨ 62 + 4 * L 4 < 3*x) : x = y := by
  rcases lt_trichotomy x y with lt|eq|gt
  · obtain ⟨_,a,b,c⟩ := discrepancy hy hx lt le_rfl
    omega
  · exact eq
  · obtain ⟨_,a,b,c⟩ := discrepancy hx hy gt le_rfl
    omega

/-- The number of sizes left in the comparison is at most five,
even counting sizes which turn out to be unattainable. -/
theorem count_tests (S : Finset ℕ) (hs : ∀ m ∈ S, Possible m) : S.card ≤ 5 := by
  have sub : S ⊆ Finset.Ioc base (base+5) := fun i hi =>
    Finset.mem_Ioc.mpr ⟨(hs i hi).1,(hs i hi).2.1⟩
  have h := Finset.card_le_card sub
  rw [Nat.card_Ioc] at h
  omega

assert_kernel_only large_factor
assert_kernel_only Answer.lower
assert_kernel_only Answer.realize
assert_kernel_only Common.le
assert_kernel_only discrepancy
assert_kernel_only five_tests
assert_kernel_only distance
assert_kernel_only distance_five
assert_kernel_only same_above
assert_kernel_only count_tests
#print axioms Zakharov.Link.distance_five
#print axioms Zakharov.Link.five_tests
#print axioms Zakharov.Link.same_above
end Zakharov.Link
