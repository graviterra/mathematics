import TetraStereo.Combinatorics.ShortLastCases
import TetraStereo.Combinatorics.SmallDouble
import TetraStereo.Combinatorics.SmallNine
import TetraStereo.Combinatorics.SmallPlaneLine
import TetraStereo.Combinatorics.ThresholdNumbers

/-! # An explicit cutoff for the three-dimensional maximum -/
namespace Zakharov.Last
open Short FiveThreshold
variable {p : ℕ} [Fact p.Prime]

theorem zero : weak p 0 = 1 := by
  have one : 1 ∈ wSizes p 0 := ⟨fun _ _ => 0,fun _ _ _ _ => Subsingleton.elim _ _⟩
  refine le_antisymm ?_ ((wSizes_iff Fact.out).mp one)
  obtain ⟨X,hX⟩ := weakAttained (Fact.out : p.Prime) 0
  have hi := Fintype.card_le_of_injective _ (EmptySimplexPacking.hollow_injective
    (Fact.out : p.Prime).two_le (fun _ => Subsingleton.elim _ _) hX)
  simpa using hi

theorem one : weak p 1 = 2 := by
  obtain ⟨_,h⟩ := weakAttained (Fact.out : p.Prime) 1
  exact le_antisymm (count_moments Fact.out h) ((wSizes_iff Fact.out).mp (binary_size p))

theorem two : weak p 2 = 4 := by
  obtain ⟨_,h⟩ := weakAttained (Fact.out : p.Prime) 2
  have le := double_weak (p := p) 1
  rw [one] at le
  exact le_antisymm (count_moments Fact.out h) le

omit [Fact p.Prime] in
theorem large (hp : 2^1048576 < p) : 3 ≤ p :=
  Nat.succ_le_of_lt (lt_of_le_of_lt (power (by decide : 1 ≤ 1048576)) hp)

theorem odd (hp : 2^1048576 < p) : p % 2 = 1 :=
  (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by have := large hp; omega)

theorem three (hp : 2^1048576 < p) : weak p 3 = 9 := by
  refine le_antisymm ?_ ((wSizes_iff Fact.out).mp (NineSlice.labels (odd hp)))
  by_contra! bad
  obtain ⟨X,hX⟩ := (wSizes_iff (Fact.out : p.Prime)).mpr (show 10 ≤ weak p 3 from bad)
  obtain ⟨t,ht,A,h⟩ := prime_root (d:=2) (by decide) (by decide) hp hX
  by_cases hle : t ≤ 1
  · have le := small_line_prime hp hX h.1 h.2.1 h.2.2 hle
    rw [two] at le
    exact absurd le (by decide)
  · have le := to_lattice (by decide) (by decide) hp hX (h.frameP (by decide) hp ht (by omega))
    rw [three_exact] at le
    exact absurd le (by decide)

assert_kernel_only zero
assert_kernel_only one
assert_kernel_only two
assert_kernel_only three
end Zakharov.Last
